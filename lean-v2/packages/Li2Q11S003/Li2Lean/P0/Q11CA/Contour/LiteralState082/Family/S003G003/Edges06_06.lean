/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G003.Coordinates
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
def q11EdgeS003G003082P06U : Rat := ((436255555055239239969 : Rat) / 315320765905721405000)
def q11EdgeS003G003082P06LogArgument : Rat := ((194941527593490381821616179222352767120961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082P06AtanArgument : Rat := ((145418518351746413323 : Rat) / 22663279837500000000)
theorem q11EdgeS003G003082P06U_exact : q11EdgeS003G003082X - pinnedEdge 6 = q11EdgeS003G003082P06U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 32 - (32 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (436255555055239239969 : Int) * 315320765905721405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G003082X - pinnedEdge 6) = N3.frac (436255555055239239969) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082P06U = N3.frac (436255555055239239969) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (436255555055239239969 : Int) * 315320765905721405000 = (436255555055239239969 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X - pinnedEdge 6) = q11EdgeS003G003082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082P06LogArgument_exact : q11EdgeS003G003082P06U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082P06LogArgument := by
  have hBridge1 : q11EdgeS003G003082P06U = N3.frac (436255555055239239969) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (436255555055239239969 : Int) * (436255555055239239969 : Int) * (99427185411370758423280913475174025000000 : Int) = (190318909316554875583959929222352767120961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082P06U * q11EdgeS003G003082P06U) = N3.frac (190318909316554875583959929222352767120961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06U ^ 2) = (q11EdgeS003G003082P06U * q11EdgeS003G003082P06U) := pow_two q11EdgeS003G003082P06U
  have hBridge8 : (q11EdgeS003G003082P06U ^ 2) = N3.frac (190318909316554875583959929222352767120961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt10 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13597967902500000 : Int) * (13597967902500000 : Int) * (3977087416454830336931236539006961 : Int) = (184904731077420249506250000000000 : Int) * 63064153181144281 * 63064153181144281 := rfl
  have hBridge14 : (q11EdgeS003G003082Y * q11EdgeS003G003082Y) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G003082Y ^ 2) = (q11EdgeS003G003082Y * q11EdgeS003G003082Y) := pow_two q11EdgeS003G003082Y
  have hBridge16 : (q11EdgeS003G003082Y ^ 2) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := hBridge15.trans hBridge14
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((190318909316554875583959929222352767120961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (194941527593490381821616179222352767120961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082P06U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (194941527593490381821616179222352767120961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082P06LogArgument = N3.frac (194941527593490381821616179222352767120961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194941527593490381821616179222352767120961 : Int) * 99427185411370758423280913475174025000000 = (194941527593490381821616179222352767120961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082P06U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082P06AtanArgument_exact : q11EdgeS003G003082P06U / q11EdgeS003G003082Y = q11EdgeS003G003082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G003082P06U = N3.frac (436255555055239239969) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (436255555055239239969 : Int) * 63064153181144281 * (22663279837500000000 : Int) = (145418518351746413323 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082P06U / q11EdgeS003G003082Y) = N3.frac (145418518351746413323) (22663279837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082P06AtanArgument = N3.frac (145418518351746413323) (22663279837500000000) := rfl
  have hInt10 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (145418518351746413323 : Int) * 22663279837500000000 = (145418518351746413323 : Int) * 22663279837500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082P06U / q11EdgeS003G003082Y) = q11EdgeS003G003082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082P06LogK : Int := 1
def q11EdgeS003G003082P06LogDown : Rat := ((1077876616131 : Rat) / 1099511627776)
def q11EdgeS003G003082P06LogUp : Rat := ((269469154033 : Rat) / 274877906944)
def q11EdgeS003G003082P06LogY : Rat := ((-21635011645 : Rat) / 2177388243907)
theorem q11EdgeS003G003082P06LogK_exact : logRed q11EdgeS003G003082P06LogArgument = q11EdgeS003G003082P06LogK := by
  have hBridge1 : q11EdgeS003G003082P06LogArgument = N3.frac (194941527593490381821616179222352767120961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-38677616461311102525472862157268941575359 : Int) * 194941527593490381821616179222352767120961 + (75833119538158384066965720836559117046810 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082P06LogArgument.num = (194941527593490381821616179222352767120961 : Int) ∧ q11EdgeS003G003082P06LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (-38677616461311102525472862157268941575359) (75833119538158384066965720836559117046810) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 194941527593490381821616179222352767120961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (194941527593490381821616179222352767120961 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 194941527593490381821616179222352767120961 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99427185411370758423280913475174025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99427185411370758423280913475174025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99427185411370758423280913475174025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198854370822741516846561826950348050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194941527593490381821616179222352767120961 : Int) * 1 * (198854370822741516846561826950348050000000 : Int) = (194941527593490381821616179222352767120961 : Int) * 99427185411370758423280913475174025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082P06LogArgument / pow2z (1 : Int)) = N3.frac (194941527593490381821616179222352767120961) (198854370822741516846561826950348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (198854370822741516846561826950348050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198854370822741516846561826950348049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (194941527593490381821616179222352767120961 : Int) * 3 ≤ (4 : Int) * 198854370822741516846561826950348050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210592900510494921921398770134333898637117 rfl
  have hBridge42 : (q11EdgeS003G003082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (198854370822741516846561826950348050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198854370822741516846561826950348049999999 rfl
  have hInt45 : (2 : Int) * 198854370822741516846561826950348050000000 ≤ (194941527593490381821616179222352767120961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187115841134988111771724883766362201362883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G003082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G003082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 194941527593490381821616179222352767120961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G003082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G003082P06LogDown_exact : rdn (q11EdgeS003G003082P06LogArgument / pow2z q11EdgeS003G003082P06LogK) = q11EdgeS003G003082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P06LogArgument = N3.frac (194941527593490381821616179222352767120961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198854370822741516846561826950348050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194941527593490381821616179222352767120961 : Int) * 1 * (198854370822741516846561826950348050000000 : Int) = (194941527593490381821616179222352767120961 : Int) * 99427185411370758423280913475174025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P06LogArgument / pow2z q11EdgeS003G003082P06LogK) = N3.frac (194941527593490381821616179222352767120961) (198854370822741516846561826950348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198854370822741516846561826950348050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1077876616131 : Int) * 198854370822741516846561826950348050000000 ≤ (194941527593490381821616179222352767120961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182945139026773304948485334971287649412736 rfl
  have hInt18 : (194941527593490381821616179222352767120961 : Int) * 1099511627776 < ((1077876616131 : Int)+1) * 198854370822741516846561826950348050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15909231795968211898076491979060400587263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082P06LogArgument / pow2z q11EdgeS003G003082P06LogK)) = N3.frac (1077876616131) 1099511627776 := root129_rdn_cert (1077876616131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P06LogDown = N3.frac (1077876616131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077876616131 : Int) * 1099511627776 = (1077876616131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082P06LogArgument / pow2z q11EdgeS003G003082P06LogK)) = q11EdgeS003G003082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P06LogUp_exact : rup (q11EdgeS003G003082P06LogArgument / pow2z q11EdgeS003G003082P06LogK) = q11EdgeS003G003082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P06LogArgument = N3.frac (194941527593490381821616179222352767120961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198854370822741516846561826950348050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194941527593490381821616179222352767120961 : Int) * 1 * (198854370822741516846561826950348050000000 : Int) = (194941527593490381821616179222352767120961 : Int) * 99427185411370758423280913475174025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P06LogArgument / pow2z q11EdgeS003G003082P06LogK) = N3.frac (194941527593490381821616179222352767120961) (198854370822741516846561826950348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198854370822741516846561826950348050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1077876616132 : Int)-1) * 198854370822741516846561826950348050000000 < (194941527593490381821616179222352767120961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182945139026773304948485334971287649412735 rfl
  have hInt18 : (194941527593490381821616179222352767120961 : Int) * 1099511627776 ≤ (1077876616132 : Int) * 198854370822741516846561826950348050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15909231795968211898076491979060400587264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082P06LogArgument / pow2z q11EdgeS003G003082P06LogK)) = N3.frac (1077876616132) 1099511627776 := root129_rup_cert (1077876616132 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P06LogUp = N3.frac (269469154033) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077876616132 : Int) * 274877906944 = (269469154033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082P06LogArgument / pow2z q11EdgeS003G003082P06LogK)) = q11EdgeS003G003082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P06LogY_exact : logCoordinate q11EdgeS003G003082P06LogDown = q11EdgeS003G003082P06LogY := by
  have hBridge1 : q11EdgeS003G003082P06LogDown = N3.frac (1077876616131) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1077876616131 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-21635011645 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082P06LogDown - (1 : Rat)) = N3.frac (-21635011645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1077876616131 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2177388243907 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082P06LogDown + (1 : Rat)) = N3.frac (2177388243907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21635011645 : Int) * 1099511627776 * (2177388243907 : Int) = (-21635011645 : Int) * 1099511627776 * (2177388243907 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082P06LogDown - (1 : Rat)) / (q11EdgeS003G003082P06LogDown + (1 : Rat))) = N3.frac (-21635011645) (2177388243907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082P06LogDown = ((q11EdgeS003G003082P06LogDown - (1 : Rat)) / (q11EdgeS003G003082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082P06LogDown = N3.frac (-21635011645) (2177388243907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt23 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21635011645 : Int) * 2177388243907 = (-21635011645 : Int) * 2177388243907 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082P06LogDown = q11EdgeS003G003082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082P06LogH0 : Rat := ((1659993032732067243067715081656300494439657547322841390582843510611510817574867158247048803596068465293192801512530829867162332 : Rat) / 1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557)
def q11EdgeS003G003082P06LogH1 : Rat := ((116714468689495124048698493852146505446264562124919847997088658432956004190509638398486572807455857191 : Rat) / 350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893)
def q11EdgeS003G003082P06LogH2 : Rat := ((73854864390882827378692808948257754208756626710646145115593607647208196264032 : Rat) / 369248280435277905583537978809378046437088130884520695250794889806153722970785)
def q11EdgeS003G003082P06LogH3 : Rat := ((2225420272877336930444784978521008201426860350973599 : Rat) / 15576745693446620891035505348563146067191476664628293)
def q11EdgeS003G003082P06LogH4 : Rat := ((52155427875308416119325364 : Rat) / 469360936905736522939840251)
def q11EdgeS003G003082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P06LogP1 : Rat := ((468073728879285606025 : Rat) / 4741019564704409322624649)
def q11EdgeS003G003082P06LogP2 : Rat := ((219093015666958967950865199362751516300625 : Rat) / 22477266512909986855751089969066588841546142373201)
def q11EdgeS003G003082P06LogP3 : Rat := ((102551684814641225608360830394671385817245723301882719211265625 : Rat) / 106565160298781502332911393595780099981843616416889089538468943666999631449)
def q11EdgeS003G003082P06LogP4 : Rat := ((48001749514042327784121121704005848954855401807012209509829731477152605085375390625 : Rat) / 505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401)
def q11EdgeS003G003082P06LogP5 : Rat := ((22468357887767228127426510072698366123613635193160786290906665791174670323674564173201797210324228515625 : Rat) / 2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249)
def q11EdgeS003G003082P06LogP6 : Rat := ((10516848058321515747562981733916120083912092720523714626367625465990577014478476003507574980447957054731593657101914306640625 : Rat) / 11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601)
theorem q11EdgeS003G003082P06LogH6_exact : hsum (q11EdgeS003G003082P06LogY ^ 2) 6 0 = q11EdgeS003G003082P06LogH6 := by
  have hBridge1 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt2 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge6 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge8 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082P06LogH5_exact : hsum (q11EdgeS003G003082P06LogY ^ 2) 5 1 = q11EdgeS003G003082P06LogH5 := by
  have hBridge1 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt2 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge6 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge8 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (468073728879285606025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4741019564704409322624649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH6)) = q11EdgeS003G003082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 5 0 q11EdgeS003G003082P06LogH6 q11EdgeS003G003082P06LogH5 q11EdgeS003G003082P06LogH6_exact hBridge32
theorem q11EdgeS003G003082P06LogH4_exact : hsum (q11EdgeS003G003082P06LogY ^ 2) 4 2 = q11EdgeS003G003082P06LogH4 := by
  have hBridge1 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt2 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge6 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge8 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P06LogH4 = N3.frac (52155427875308416119325364) (469360936905736522939840251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52151215211748502548871139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (468073728879285606025 : Int) * (1 : Int) * (52151215211748502548871139 : Int) = (468073728879285606025 : Int) * 4741019564704409322624649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH5) = N3.frac (468073728879285606025) (52151215211748502548871139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52151215211748502548871139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (469360936905736522939840251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52151215211748502548871139 + (468073728879285606025 : Int) * 9) * (469360936905736522939840251 : Int) = (52155427875308416119325364 : Int) * 9 * 52151215211748502548871139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH5)) = N3.frac (52155427875308416119325364) (469360936905736522939840251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469360936905736522939840251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469360936905736522939840251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52155427875308416119325364 : Int) * 469360936905736522939840251 = (52155427875308416119325364 : Int) * 469360936905736522939840251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH5)) = q11EdgeS003G003082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 4 1 q11EdgeS003G003082P06LogH5 q11EdgeS003G003082P06LogH4 q11EdgeS003G003082P06LogH5_exact hBridge32
theorem q11EdgeS003G003082P06LogH3_exact : hsum (q11EdgeS003G003082P06LogY ^ 2) 3 3 = q11EdgeS003G003082P06LogH3 := by
  have hBridge1 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt2 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge6 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge8 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P06LogH3 = N3.frac (2225420272877336930444784978521008201426860350973599) (15576745693446620891035505348563146067191476664628293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P06LogH4 = N3.frac (52155427875308416119325364) (469360936905736522939840251) := rfl
  have hInt19 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469360936905736522939840251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2225249384778088698719357906937592295313068094946899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (468073728879285606025 : Int) * (52155427875308416119325364 : Int) * (2225249384778088698719357906937592295313068094946899 : Int) = (24412585606890246489581654773700873398893718100 : Int) * 4741019564704409322624649 * 469360936905736522939840251 := rfl
  have hBridge23 : ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH4) = N3.frac (24412585606890246489581654773700873398893718100) (2225249384778088698719357906937592295313068094946899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2225249384778088698719357906937592295313068094946899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15576745693446620891035505348563146067191476664628293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2225249384778088698719357906937592295313068094946899 + (24412585606890246489581654773700873398893718100 : Int) * 7) * (15576745693446620891035505348563146067191476664628293 : Int) = (2225420272877336930444784978521008201426860350973599 : Int) * 7 * 2225249384778088698719357906937592295313068094946899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH4)) = N3.frac (2225420272877336930444784978521008201426860350973599) (15576745693446620891035505348563146067191476664628293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15576745693446620891035505348563146067191476664628293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15576745693446620891035505348563146067191476664628293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2225420272877336930444784978521008201426860350973599 : Int) * 15576745693446620891035505348563146067191476664628293 = (2225420272877336930444784978521008201426860350973599 : Int) * 15576745693446620891035505348563146067191476664628293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH4)) = q11EdgeS003G003082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 3 2 q11EdgeS003G003082P06LogH4 q11EdgeS003G003082P06LogH3 q11EdgeS003G003082P06LogH4_exact hBridge32
theorem q11EdgeS003G003082P06LogH2_exact : hsum (q11EdgeS003G003082P06LogY ^ 2) 2 4 = q11EdgeS003G003082P06LogH2 := by
  have hBridge1 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt2 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge6 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge8 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P06LogH2 = N3.frac (73854864390882827378692808948257754208756626710646145115593607647208196264032) (369248280435277905583537978809378046437088130884520695250794889806153722970785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P06LogH3 = N3.frac (2225420272877336930444784978521008201426860350973599) (15576745693446620891035505348563146067191476664628293) := rfl
  have hInt19 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15576745693446620891035505348563146067191476664628293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73849656087055581116707595761875609287417626176904139050158977961230744594157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (468073728879285606025 : Int) * (2225420272877336930444784978521008201426860350973599 : Int) * (73849656087055581116707595761875609287417626176904139050158977961230744594157 : Int) = (1041660765449252397042637276428984267800106748401213086925937195490333975 : Int) * 4741019564704409322624649 * 15576745693446620891035505348563146067191476664628293 := rfl
  have hBridge23 : ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH3) = N3.frac (1041660765449252397042637276428984267800106748401213086925937195490333975) (73849656087055581116707595761875609287417626176904139050158977961230744594157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73849656087055581116707595761875609287417626176904139050158977961230744594157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (369248280435277905583537978809378046437088130884520695250794889806153722970785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73849656087055581116707595761875609287417626176904139050158977961230744594157 + (1041660765449252397042637276428984267800106748401213086925937195490333975 : Int) * 5) * (369248280435277905583537978809378046437088130884520695250794889806153722970785 : Int) = (73854864390882827378692808948257754208756626710646145115593607647208196264032 : Int) * 5 * 73849656087055581116707595761875609287417626176904139050158977961230744594157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH3)) = N3.frac (73854864390882827378692808948257754208756626710646145115593607647208196264032) (369248280435277905583537978809378046437088130884520695250794889806153722970785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369248280435277905583537978809378046437088130884520695250794889806153722970785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369248280435277905583537978809378046437088130884520695250794889806153722970785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73854864390882827378692808948257754208756626710646145115593607647208196264032 : Int) * 369248280435277905583537978809378046437088130884520695250794889806153722970785 = (73854864390882827378692808948257754208756626710646145115593607647208196264032 : Int) * 369248280435277905583537978809378046437088130884520695250794889806153722970785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH3)) = q11EdgeS003G003082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 2 3 q11EdgeS003G003082P06LogH3 q11EdgeS003G003082P06LogH2 q11EdgeS003G003082P06LogH3_exact hBridge32
theorem q11EdgeS003G003082P06LogH1_exact : hsum (q11EdgeS003G003082P06LogY ^ 2) 1 5 = q11EdgeS003G003082P06LogH1 := by
  have hBridge1 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt2 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge6 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge8 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P06LogH1 = N3.frac (116714468689495124048698493852146505446264562124919847997088658432956004190509638398486572807455857191) (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P06LogH2 = N3.frac (73854864390882827378692808948257754208756626710646145115593607647208196264032) (369248280435277905583537978809378046437088130884520695250794889806153722970785) := rfl
  have hInt19 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (369248280435277905583537978809378046437088130884520695250794889806153722970785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (468073728879285606025 : Int) * (73854864390882827378692808948257754208756626710646145115593607647208196264032 : Int) * (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 : Int) = (6913904354262898683231362041528426961155753357301716662418017778338573639030532760532503605998560 : Int) * 4741019564704409322624649 * 369248280435277905583537978809378046437088130884520695250794889806153722970785 := rfl
  have hBridge23 : ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH2) = N3.frac (6913904354262898683231362041528426961155753357301716662418017778338573639030532760532503605998560) (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 + (6913904354262898683231362041528426961155753357301716662418017778338573639030532760532503605998560 : Int) * 3) * (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 : Int) = (116714468689495124048698493852146505446264562124919847997088658432956004190509638398486572807455857191 : Int) * 3 * 350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH2)) = N3.frac (116714468689495124048698493852146505446264562124919847997088658432956004190509638398486572807455857191) (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116714468689495124048698493852146505446264562124919847997088658432956004190509638398486572807455857191 : Int) * 350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 = (116714468689495124048698493852146505446264562124919847997088658432956004190509638398486572807455857191 : Int) * 350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH2)) = q11EdgeS003G003082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 1 4 q11EdgeS003G003082P06LogH2 q11EdgeS003G003082P06LogH1 q11EdgeS003G003082P06LogH2_exact hBridge32
theorem q11EdgeS003G003082P06LogH0_exact : hsum (q11EdgeS003G003082P06LogY ^ 2) 0 6 = q11EdgeS003G003082P06LogH0 := by
  have hBridge1 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt2 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge6 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge8 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P06LogH0 = N3.frac (1659993032732067243067715081656300494439657547322841390582843510611510817574867158247048803596068465293192801512530829867162332) (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P06LogH1 = N3.frac (116714468689495124048698493852146505446264562124919847997088658432956004190509638398486572807455857191) (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893) := rfl
  have hInt19 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (468073728879285606025 : Int) * (116714468689495124048698493852146505446264562124919847997088658432956004190509638398486572807455857191 : Int) * (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 : Int) = (54630976573656609484825365265801702385694734056503533533682031799903338407311415641926266644746165884656087076624289175775 : Int) * 4741019564704409322624649 * 350122664355422583450045787470314931057910219114687638841278721245532996850611823597178120911549575893 := rfl
  have hBridge23 : ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH1) = N3.frac (54630976573656609484825365265801702385694734056503533533682031799903338407311415641926266644746165884656087076624289175775) (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 + (54630976573656609484825365265801702385694734056503533533682031799903338407311415641926266644746165884656087076624289175775 : Int) * 1) * (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 : Int) = (1659993032732067243067715081656300494439657547322841390582843510611510817574867158247048803596068465293192801512530829867162332 : Int) * 1 * 1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH1)) = N3.frac (1659993032732067243067715081656300494439657547322841390582843510611510817574867158247048803596068465293192801512530829867162332) (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1659993032732067243067715081656300494439657547322841390582843510611510817574867158247048803596068465293192801512530829867162332 : Int) * 1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 = (1659993032732067243067715081656300494439657547322841390582843510611510817574867158247048803596068465293192801512530829867162332 : Int) * 1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P06LogY ^ 2) * q11EdgeS003G003082P06LogH1)) = q11EdgeS003G003082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 0 5 q11EdgeS003G003082P06LogH1 q11EdgeS003G003082P06LogH0 q11EdgeS003G003082P06LogH1_exact hBridge32
theorem q11EdgeS003G003082P06LogP0_exact : (q11EdgeS003G003082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P06LogP0 := by
  have hBridge1 : q11EdgeS003G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082P06LogP1_exact : (q11EdgeS003G003082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P06LogP1 := by
  have hBridge1 : q11EdgeS003G003082P06LogP1 = N3.frac (468073728879285606025) (4741019564704409322624649) := rfl
  have hBridge2 : q11EdgeS003G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt4 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge8 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge10 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (468073728879285606025 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 1 * 4741019564704409322624649 := rfl
  have hBridge15 : (q11EdgeS003G003082P06LogP0 * (q11EdgeS003G003082P06LogY ^ 2)) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (468073728879285606025 : Int) * 4741019564704409322624649 = (468073728879285606025 : Int) * 4741019564704409322624649 := rfl
  have hBridge19 : (q11EdgeS003G003082P06LogP0 * (q11EdgeS003G003082P06LogY ^ 2)) = q11EdgeS003G003082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 0 q11EdgeS003G003082P06LogP0 q11EdgeS003G003082P06LogP1 q11EdgeS003G003082P06LogP0_exact hBridge19
theorem q11EdgeS003G003082P06LogP2_exact : (q11EdgeS003G003082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P06LogP2 := by
  have hBridge1 : q11EdgeS003G003082P06LogP2 = N3.frac (219093015666958967950865199362751516300625) (22477266512909986855751089969066588841546142373201) := rfl
  have hBridge2 : q11EdgeS003G003082P06LogP1 = N3.frac (468073728879285606025) (4741019564704409322624649) := rfl
  have hBridge3 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt4 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge8 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge10 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge9.trans hBridge8
  have hInt11 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22477266512909986855751089969066588841546142373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (468073728879285606025 : Int) * (468073728879285606025 : Int) * (22477266512909986855751089969066588841546142373201 : Int) = (219093015666958967950865199362751516300625 : Int) * 4741019564704409322624649 * 4741019564704409322624649 := rfl
  have hBridge15 : (q11EdgeS003G003082P06LogP1 * (q11EdgeS003G003082P06LogY ^ 2)) = N3.frac (219093015666958967950865199362751516300625) (22477266512909986855751089969066588841546142373201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22477266512909986855751089969066588841546142373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22477266512909986855751089969066588841546142373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219093015666958967950865199362751516300625 : Int) * 22477266512909986855751089969066588841546142373201 = (219093015666958967950865199362751516300625 : Int) * 22477266512909986855751089969066588841546142373201 := rfl
  have hBridge19 : (q11EdgeS003G003082P06LogP1 * (q11EdgeS003G003082P06LogY ^ 2)) = q11EdgeS003G003082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 1 q11EdgeS003G003082P06LogP1 q11EdgeS003G003082P06LogP2 q11EdgeS003G003082P06LogP1_exact hBridge19
theorem q11EdgeS003G003082P06LogP3_exact : (q11EdgeS003G003082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P06LogP3 := by
  have hBridge1 : q11EdgeS003G003082P06LogP3 = N3.frac (102551684814641225608360830394671385817245723301882719211265625) (106565160298781502332911393595780099981843616416889089538468943666999631449) := rfl
  have hBridge2 : q11EdgeS003G003082P06LogP2 = N3.frac (219093015666958967950865199362751516300625) (22477266512909986855751089969066588841546142373201) := rfl
  have hBridge3 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt4 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge8 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge10 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge9.trans hBridge8
  have hInt11 : (22477266512909986855751089969066588841546142373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106565160298781502332911393595780099981843616416889089538468943666999631449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219093015666958967950865199362751516300625 : Int) * (468073728879285606025 : Int) * (106565160298781502332911393595780099981843616416889089538468943666999631449 : Int) = (102551684814641225608360830394671385817245723301882719211265625 : Int) * 22477266512909986855751089969066588841546142373201 * 4741019564704409322624649 := rfl
  have hBridge15 : (q11EdgeS003G003082P06LogP2 * (q11EdgeS003G003082P06LogY ^ 2)) = N3.frac (102551684814641225608360830394671385817245723301882719211265625) (106565160298781502332911393595780099981843616416889089538468943666999631449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106565160298781502332911393595780099981843616416889089538468943666999631449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106565160298781502332911393595780099981843616416889089538468943666999631449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102551684814641225608360830394671385817245723301882719211265625 : Int) * 106565160298781502332911393595780099981843616416889089538468943666999631449 = (102551684814641225608360830394671385817245723301882719211265625 : Int) * 106565160298781502332911393595780099981843616416889089538468943666999631449 := rfl
  have hBridge19 : (q11EdgeS003G003082P06LogP2 * (q11EdgeS003G003082P06LogY ^ 2)) = q11EdgeS003G003082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 2 q11EdgeS003G003082P06LogP2 q11EdgeS003G003082P06LogP3 q11EdgeS003G003082P06LogP2_exact hBridge19
theorem q11EdgeS003G003082P06LogP4_exact : (q11EdgeS003G003082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P06LogP4 := by
  have hBridge1 : q11EdgeS003G003082P06LogP4 = N3.frac (48001749514042327784121121704005848954855401807012209509829731477152605085375390625) (505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401) := rfl
  have hBridge2 : q11EdgeS003G003082P06LogP3 = N3.frac (102551684814641225608360830394671385817245723301882719211265625) (106565160298781502332911393595780099981843616416889089538468943666999631449) := rfl
  have hBridge3 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt4 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge8 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge10 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge9.trans hBridge8
  have hInt11 : (106565160298781502332911393595780099981843616416889089538468943666999631449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102551684814641225608360830394671385817245723301882719211265625 : Int) * (468073728879285606025 : Int) * (505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401 : Int) = (48001749514042327784121121704005848954855401807012209509829731477152605085375390625 : Int) * 106565160298781502332911393595780099981843616416889089538468943666999631449 * 4741019564704409322624649 := rfl
  have hBridge15 : (q11EdgeS003G003082P06LogP3 * (q11EdgeS003G003082P06LogY ^ 2)) = N3.frac (48001749514042327784121121704005848954855401807012209509829731477152605085375390625) (505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48001749514042327784121121704005848954855401807012209509829731477152605085375390625 : Int) * 505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401 = (48001749514042327784121121704005848954855401807012209509829731477152605085375390625 : Int) * 505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401 := rfl
  have hBridge19 : (q11EdgeS003G003082P06LogP3 * (q11EdgeS003G003082P06LogY ^ 2)) = q11EdgeS003G003082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 3 q11EdgeS003G003082P06LogP3 q11EdgeS003G003082P06LogP4 q11EdgeS003G003082P06LogP3_exact hBridge19
theorem q11EdgeS003G003082P06LogP5_exact : (q11EdgeS003G003082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P06LogP5 := by
  have hBridge1 : q11EdgeS003G003082P06LogP5 = N3.frac (22468357887767228127426510072698366123613635193160786290906665791174670323674564173201797210324228515625) (2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249) := rfl
  have hBridge2 : q11EdgeS003G003082P06LogP4 = N3.frac (48001749514042327784121121704005848954855401807012209509829731477152605085375390625) (505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401) := rfl
  have hBridge3 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt4 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge8 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge10 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge9.trans hBridge8
  have hInt11 : (505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48001749514042327784121121704005848954855401807012209509829731477152605085375390625 : Int) * (468073728879285606025 : Int) * (2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249 : Int) = (22468357887767228127426510072698366123613635193160786290906665791174670323674564173201797210324228515625 : Int) * 505227509892384680303096374416038861555426001608495871343836538593842708298141159591887620362986401 * 4741019564704409322624649 := rfl
  have hBridge15 : (q11EdgeS003G003082P06LogP4 * (q11EdgeS003G003082P06LogY ^ 2)) = N3.frac (22468357887767228127426510072698366123613635193160786290906665791174670323674564173201797210324228515625) (2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22468357887767228127426510072698366123613635193160786290906665791174670323674564173201797210324228515625 : Int) * 2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249 = (22468357887767228127426510072698366123613635193160786290906665791174670323674564173201797210324228515625 : Int) * 2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249 := rfl
  have hBridge19 : (q11EdgeS003G003082P06LogP4 * (q11EdgeS003G003082P06LogY ^ 2)) = q11EdgeS003G003082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 4 q11EdgeS003G003082P06LogP4 q11EdgeS003G003082P06LogP5 q11EdgeS003G003082P06LogP4_exact hBridge19
theorem q11EdgeS003G003082P06LogP6_exact : (q11EdgeS003G003082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P06LogP6 := by
  have hBridge1 : q11EdgeS003G003082P06LogP6 = N3.frac (10516848058321515747562981733916120083912092720523714626367625465990577014478476003507574980447957054731593657101914306640625) (11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601) := rfl
  have hBridge2 : q11EdgeS003G003082P06LogP5 = N3.frac (22468357887767228127426510072698366123613635193160786290906665791174670323674564173201797210324228515625) (2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249) := rfl
  have hBridge3 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hInt4 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge8 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge10 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge9.trans hBridge8
  have hInt11 : (2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22468357887767228127426510072698366123613635193160786290906665791174670323674564173201797210324228515625 : Int) * (468073728879285606025 : Int) * (11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601 : Int) = (10516848058321515747562981733916120083912092720523714626367625465990577014478476003507574980447957054731593657101914306640625 : Int) * 2395293509026686271945498205326168387788271071556688148700302782943305792549004107981828105814464241164946818795749214398249 * 4741019564704409322624649 := rfl
  have hBridge15 : (q11EdgeS003G003082P06LogP5 * (q11EdgeS003G003082P06LogY ^ 2)) = N3.frac (10516848058321515747562981733916120083912092720523714626367625465990577014478476003507574980447957054731593657101914306640625) (11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10516848058321515747562981733916120083912092720523714626367625465990577014478476003507574980447957054731593657101914306640625 : Int) * 11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601 = (10516848058321515747562981733916120083912092720523714626367625465990577014478476003507574980447957054731593657101914306640625 : Int) * 11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601 := rfl
  have hBridge19 : (q11EdgeS003G003082P06LogP5 * (q11EdgeS003G003082P06LogY ^ 2)) = q11EdgeS003G003082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06LogY ^ 2) 5 q11EdgeS003G003082P06LogP5 q11EdgeS003G003082P06LogP6 q11EdgeS003G003082P06LogP5_exact hBridge19
def q11EdgeS003G003082P06LogPositive : QI := ⟨((46267042735 : Rat) / 68719476736), ((370136341881 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082P06LogPositive_exact : logPos q11EdgeS003G003082P06LogArgument q11EdgeS003G003082P06LogK = q11EdgeS003G003082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082P06LogArgument q11EdgeS003G003082P06LogK q11EdgeS003G003082P06LogDown q11EdgeS003G003082P06LogUp q11EdgeS003G003082P06LogY q11EdgeS003G003082P06LogH0 q11EdgeS003G003082P06LogP6 q11EdgeS003G003082P06LogPositive
    q11EdgeS003G003082P06LogDown_exact q11EdgeS003G003082P06LogUp_exact q11EdgeS003G003082P06LogY_exact q11EdgeS003G003082P06LogH0_exact q11EdgeS003G003082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P06LogDown = N3.frac (1077876616131) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082P06LogUp = N3.frac (269469154033) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G003082P06LogY = N3.frac (-21635011645) (2177388243907) := rfl
  have hBridge7 : q11EdgeS003G003082P06LogH0 = N3.frac (1659993032732067243067715081656300494439657547322841390582843510611510817574867158247048803596068465293192801512530829867162332) (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557) := rfl
  have hBridge8 : q11EdgeS003G003082P06LogP6 = N3.frac (10516848058321515747562981733916120083912092720523714626367625465990577014478476003507574980447957054731593657101914306640625) (11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1077876616131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1077876616130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2177388243907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2177388243906 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21635011645 : Int) * 1 < (0 : Int) * 2177388243907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21635011644 rfl
  have hBridge16 : q11EdgeS003G003082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082P06LogY) = N3.frac (21635011645) (2177388243907) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21635011645) (2177388243907))
  have hInt18 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21635011645 : Int) * (1659993032732067243067715081656300494439657547322841390582843510611510817574867158247048803596068465293192801512530829867162332 : Int) * (3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 : Int) = (-35913968593777140968693061315176187084821248786141812059747812689292717609275721628002958652684259122835504599953778117597570855925356140 : Int) * 2177388243907 * 1659938401755493586458230256291034692737271852588784887049309828579710914236459846831406877329423719127308145425454205577986557 := rfl
  have hBridge22 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0) = N3.frac (-35913968593777140968693061315176187084821248786141812059747812689292717609275721628002958652684259122835504599953778117597570855925356140) (3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35913968593777140968693061315176187084821248786141812059747812689292717609275721628002958652684259122835504599953778117597570855925356140 : Int) * (3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 : Int) = (-71827937187554281937386122630352374169642497572283624119495625378585435218551443256005917305368518245671009199907556235195141711850712280 : Int) * 1 * 3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) = N3.frac (-71827937187554281937386122630352374169642497572283624119495625378585435218551443256005917305368518245671009199907556235195141711850712280) (3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24726711338547933676680500627771775906520126163577274054598392004471147772865943951204879981208277038917788262164815160498078650049794647645807123095152875561107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21635011645 : Int) * (10516848058321515747562981733916120083912092720523714626367625465990577014478476003507574980447957054731593657101914306640625 : Int) * (24726711338547933676680500627771775906520126163577274054598392004471147772865943951204879981208277038917788262164815160498078650049794647645807123095152875561107 : Int) = (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125 : Int) * 2177388243907 * 11356133389504997291564537985026099892513038411344057310366092586626087425234656535489085261640074312925478977311353898073142422353685167101829839601 := rfl
  have hBridge32 : ((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) = N3.frac (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125) (24726711338547933676680500627771775906520126163577274054598392004471147772865943951204879981208277038917788262164815160498078650049794647645807123095152875561107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2177388243907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21635011645 : Int) * (-21635011645 : Int) * (4741019564704409322624649 : Int) = (468073728879285606025 : Int) * 2177388243907 * 2177388243907 := rfl
  have hBridge37 : (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) = N3.frac (468073728879285606025) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082P06LogY ^ 2) = (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogY) := pow_two q11EdgeS003G003082P06LogY
  have hBridge39 : (q11EdgeS003G003082P06LogY ^ 2) = N3.frac (468073728879285606025) (4741019564704409322624649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4741019564704409322624649 - (468073728879285606025 : Int) * 1) * (4741019564704409322624649 : Int) = (4740551490975530037018624 : Int) * 1 * 4741019564704409322624649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2)) = N3.frac (4740551490975530037018624) (4741019564704409322624649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24726711338547933676680500627771775906520126163577274054598392004471147772865943951204879981208277038917788262164815160498078650049794647645807123095152875561107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4741019564704409322624649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24724270107538190427937999252670854441711786966893152033579863523510236529125807806831092920053312812464789267733351069893227749948242678958516191756033858732032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4740551490975530037018624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125 : Int) * 4741019564704409322624649 * (24724270107538190427937999252670854441711786966893152033579863523510236529125807806831092920053312812464789267733351069893227749948242678958516191756033858732032 : Int) = (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125 : Int) * 24726711338547933676680500627771775906520126163577274054598392004471147772865943951204879981208277038917788262164815160498078650049794647645807123095152875561107 * (4740551490975530037018624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))) = N3.frac (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125) (24724270107538190427937999252670854441711786966893152033579863523510236529125807806831092920053312812464789267733351069893227749948242678958516191756033858732032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24724270107538190427937999252670854441711786966893152033579863523510236529125807806831092920053312812464789267733351069893227749948242678958516191756033858732032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12362135053769095213968999626335427220855893483446576016789931761755118264562903903415546460026656406232394633866675534946613874974121339479258095878016929366016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125 : Int) * (12362135053769095213968999626335427220855893483446576016789931761755118264562903903415546460026656406232394633866675534946613874974121339479258095878016929366016 : Int) = (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125 : Int) * 1 * 24724270107538190427937999252670854441711786966893152033579863523510236529125807806831092920053312812464789267733351069893227749948242678958516191756033858732032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2)))) = N3.frac (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125) (12362135053769095213968999626335427220855893483446576016789931761755118264562903903415546460026656406232394633866675534946613874974121339479258095878016929366016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G003082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G003082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G003082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G003082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((269469154033 : Int) * 1099511627776 - (1077876616131 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G003082P06LogUp - q11EdgeS003G003082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077876616131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1077876616131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1077876616131 : Int) = (1 : Int) * 1099511627776 * (1077876616131 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082P06LogUp - q11EdgeS003G003082P06LogDown) / q11EdgeS003G003082P06LogDown) = N3.frac (1) (1077876616131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12362135053769095213968999626335427220855893483446576016789931761755118264562903903415546460026656406232394633866675534946613874974121339479258095878016929366016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71827937187554281937386122630352374169642497572283624119495625378585435218551443256005917305368518245671009199907556235195141711850712280 : Int) * 12362135053769095213968999626335427220855893483446576016789931761755118264562903903415546460026656406232394633866675534946613874974121339479258095878016929366016 - (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125 : Int) * 3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199) * (135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176 : Int) = (-2702412974032993419981765188890792580652021931337696705318064796677938536211305247057543389531113593534946662904974608465717096507350427144309245171347073522095 : Int) * 3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 * 12362135053769095213968999626335427220855893483446576016789931761755118264562903903415546460026656406232394633866675534946613874974121339479258095878016929366016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))))) = N3.frac (-2702412974032993419981765188890792580652021931337696705318064796677938536211305247057543389531113593534946662904974608465717096507350427144309245171347073522095) (135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (64841978831987403561429498619885301317889608534771125881523728074696684317680331677232270746370897516515894399897304002958656608922641150604171302155583488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2702412974032993419981765188890792580652021931337696705318064796677938536211305247057543389531113593534946662904974608465717096507350427144309245171347073522095 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176) * (64841978831987403561429498619885301317889608534771125881523728074696684317680331677232270746370897516515894399897304002958656608922641150604171302155583488000000000000000000000 : Int) = (43656423886490576458447307568510662142969277055038832188621809156094608925632865485580375286912226605381286779088119759536969659948713721017442864563662035242821130947150559621 : Int) * 135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))))) + ((q11EdgeS003G003082P06LogK : Rat) * L2.lo)) = N3.frac (43656423886490576458447307568510662142969277055038832188621809156094608925632865485580375286912226605381286779088119759536969659948713721017442864563662035242821130947150559621) (64841978831987403561429498619885301317889608534771125881523728074696684317680331677232270746370897516515894399897304002958656608922641150604171302155583488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12362135053769095213968999626335427220855893483446576016789931761755118264562903903415546460026656406232394633866675534946613874974121339479258095878016929366016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71827937187554281937386122630352374169642497572283624119495625378585435218551443256005917305368518245671009199907556235195141711850712280 : Int) * 12362135053769095213968999626335427220855893483446576016789931761755118264562903903415546460026656406232394633866675534946613874974121339479258095878016929366016 + (227532130210481632352575990184197549468656503164850296440120401007704685168511161937739445547702198195577931120808052975962022705078125 : Int) * 3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199) * (135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176 : Int) = (-2702412974032993419981760183183927950056110174665912652971976486234868909504783564408721220028039886289384032637172559017356793792865769367143774006847561803345 : Int) * 3614330361592186426208287253552590568727221686034354897015278074567531947519046791644755218922516481730922289335986708061299913283083158199 * 12362135053769095213968999626335427220855893483446576016789931761755118264562903903415546460026656406232394633866675534946613874974121339479258095878016929366016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))))) = N3.frac (-2702412974032993419981760183183927950056110174665912652971976486234868909504783564408721220028039886289384032637172559017356793792865769367143774006847561803345) (135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1077876616131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45327828530486682451219665296563233143138276105970778728229749793102100303397314312523670353431073489518780324177810294804250874905111578090613018219395407675392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2702412974032993419981760183183927950056110174665912652971976486234868909504783564408721220028039886289384032637172559017356793792865769367143774006847561803345 : Int) * 1077876616131 + (1 : Int) * 135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176) * (45327828530486682451219665296563233143138276105970778728229749793102100303397314312523670353431073489518780324177810294804250874905111578090613018219395407675392 : Int) = (-900804324635611581695566160864874120645427187374955719069667921241513496398853461587504422097756839058465922692325721446192251988568171071117655805929574457883 : Int) * 135983485591460047353658995889689699429414828317912336184689249379306300910191942937571011060293220468556340972533430884412752624715334734271839054658186223026176 * 1077876616131 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))))) + ((q11EdgeS003G003082P06LogUp - q11EdgeS003G003082P06LogDown) / q11EdgeS003G003082P06LogDown)) = N3.frac (-900804324635611581695566160864874120645427187374955719069667921241513496398853461587504422097756839058465922692325721446192251988568171071117655805929574457883) (45327828530486682451219665296563233143138276105970778728229749793102100303397314312523670353431073489518780324177810294804250874905111578090613018219395407675392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45327828530486682451219665296563233143138276105970778728229749793102100303397314312523670353431073489518780324177810294804250874905111578090613018219395407675392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21613992943995801187143166206628433772629869511590375293841242691565561439226777225744090248790299172171964799965768000986218869640880383534723767385194496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-900804324635611581695566160864874120645427187374955719069667921241513496398853461587504422097756839058465922692325721446192251988568171071117655805929574457883 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45327828530486682451219665296563233143138276105970778728229749793102100303397314312523670353431073489518780324177810294804250874905111578090613018219395407675392) * (21613992943995801187143166206628433772629869511590375293841242691565561439226777225744090248790299172171964799965768000986218869640880383534723767385194496000000000000000000000 : Int) = (14552141295516911200843928361543798828207922725618889530431601234530358581671436505395601847624235927140823401963949075468090641945989008311357715715358519461356903626559078953 : Int) * 45327828530486682451219665296563233143138276105970778728229749793102100303397314312523670353431073489518780324177810294804250874905111578090613018219395407675392 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))))) + ((q11EdgeS003G003082P06LogUp - q11EdgeS003G003082P06LogDown) / q11EdgeS003G003082P06LogDown)) + ((q11EdgeS003G003082P06LogK : Rat) * L2.hi)) = N3.frac (14552141295516911200843928361543798828207922725618889530431601234530358581671436505395601847624235927140823401963949075468090641945989008311357715715358519461356903626559078953) (21613992943995801187143166206628433772629869511590375293841242691565561439226777225744090248790299172171964799965768000986218869640880383534723767385194496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (64841978831987403561429498619885301317889608534771125881523728074696684317680331677232270746370897516515894399897304002958656608922641150604171302155583488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (740272683760 : Int) * 64841978831987403561429498619885301317889608534771125881523728074696684317680331677232270746370897516515894399897304002958656608922641150604171302155583488000000000000000000000 ≤ (43656423886490576458447307568510662142969277055038832188621809156094608925632865485580375286912226605381286779088119759536969659948713721017442864563662035242821130947150559621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49876608978387404803974662857324839292851288929304071295432083058006912542051933498902718808213355495914771092927502649111089288150311607980690618865586226110760437835047632896 rfl
  have hInt115 : (43656423886490576458447307568510662142969277055038832188621809156094608925632865485580375286912226605381286779088119759536969659948713721017442864563662035242821130947150559621 : Int) * 1099511627776 < ((740272683760 : Int)+1) * 64841978831987403561429498619885301317889608534771125881523728074696684317680331677232270746370897516515894399897304002958656608922641150604171302155583488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14965369853599998757454835762560462025038319605467054586091645016689771775628398178329551938157542020601123306969801353847567320772329542623480683289997261889239562164952367103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))))) + ((q11EdgeS003G003082P06LogK : Rat) * L2.lo))) = N3.frac (740272683760) 1099511627776 := root129_rdn_cert (740272683760 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21613992943995801187143166206628433772629869511590375293841242691565561439226777225744090248790299172171964799965768000986218869640880383534723767385194496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((740272683762 : Int)-1) * 21613992943995801187143166206628433772629869511590375293841242691565561439226777225744090248790299172171964799965768000986218869640880383534723767385194496000000000000000000000 < (14552141295516911200843928361543798828207922725618889530431601234530358581671436505395601847624235927140823401963949075468090641945989008311357715715358519461356903626559078953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17059369853693081415642353724810930768610430549328459256040377723391713255295365655131810753030286399253004217526273467952831004595956218780291005500124380133130525444331798527 rfl
  have hInt119 : (14552141295516911200843928361543798828207922725618889530431601234530358581671436505395601847624235927140823401963949075468090641945989008311357715715358519461356903626559078953 : Int) * 1099511627776 ≤ (740272683762 : Int) * 21613992943995801187143166206628433772629869511590375293841242691565561439226777225744090248790299172171964799965768000986218869640880383534723767385194496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4554623090302719771500812481817503004019438962261916037800864968173848183931411570612279495760012772918960582439494533033387865044924164754432761885070115866869474555668201472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))))) + ((q11EdgeS003G003082P06LogUp - q11EdgeS003G003082P06LogDown) / q11EdgeS003G003082P06LogDown)) + ((q11EdgeS003G003082P06LogK : Rat) * L2.hi))) = N3.frac (740272683762) 1099511627776 := root129_rup_cert (740272683762 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082P06LogPositive.lo = N3.frac (46267042735) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G003082P06LogPositive.hi = N3.frac (370136341881) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (740272683760 : Int) * 68719476736 = (46267042735 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))))) + ((q11EdgeS003G003082P06LogK : Rat) * L2.lo))) = q11EdgeS003G003082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (740272683762 : Int) * 549755813888 = (370136341881 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082P06LogY * q11EdgeS003G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P06LogY) * q11EdgeS003G003082P06LogP6) / ((1 : Rat) - (q11EdgeS003G003082P06LogY ^ 2))))) + ((q11EdgeS003G003082P06LogUp - q11EdgeS003G003082P06LogDown) / q11EdgeS003G003082P06LogDown)) + ((q11EdgeS003G003082P06LogK : Rat) * L2.hi))) = q11EdgeS003G003082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082P06LogValue : QI := ⟨((46267042735 : Rat) / 68719476736), ((370136341881 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082P06LogValue_exact : logI q11EdgeS003G003082P06LogArgument = q11EdgeS003G003082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082P06LogArgument q11EdgeS003G003082P06LogK q11EdgeS003G003082P06LogPositive q11EdgeS003G003082P06LogValue q11EdgeS003G003082P06LogK_exact q11EdgeS003G003082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P06LogArgument = N3.frac (194941527593490381821616179222352767120961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (194941527593490381821616179222352767120961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194941527593490381821616179222352767120960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P06LogPositive.lo = N3.frac (46267042735) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G003082P06LogPositive.hi = N3.frac (370136341881) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G003082P06LogValue.lo = N3.frac (46267042735) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G003082P06LogValue.hi = N3.frac (370136341881) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46267042735 : Int) * 68719476736 = (46267042735 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G003082P06LogPositive.lo = q11EdgeS003G003082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (370136341881 : Int) * 549755813888 = (370136341881 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G003082P06LogPositive.hi = q11EdgeS003G003082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082P06AtanMagnitude : Rat := ((145418518351746413323 : Rat) / 22663279837500000000)
def q11EdgeS003G003082P06AtanReduced : Rat := ((22663279837500000000 : Rat) / 145418518351746413323)
def q11EdgeS003G003082P06AtanRatio : Rat := ((-54765399001746413323 : Rat) / 604337353244485653292)
def q11EdgeS003G003082P06AtanDown : Rat := ((-49819188471 : Rat) / 549755813888)
def q11EdgeS003G003082P06AtanUp : Rat := ((-99638376941 : Rat) / 1099511627776)
def q11EdgeS003G003082P06AtanIndex : Nat := 1
theorem q11EdgeS003G003082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082P06AtanArgument = q11EdgeS003G003082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082P06AtanArgument = N3.frac (145418518351746413323) (22663279837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt5 : (0 : Int) * 22663279837500000000 ≤ (145418518351746413323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145418518351746413323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082P06AtanMagnitude = N3.frac (145418518351746413323) (22663279837500000000) := rfl
  have hInt8 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145418518351746413323 : Int) * 22663279837500000000 = (145418518351746413323 : Int) * 22663279837500000000 := rfl
  have hBridge11 : q11EdgeS003G003082P06AtanArgument = q11EdgeS003G003082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082P06AtanMagnitude = q11EdgeS003G003082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G003082P06AtanMagnitude = N3.frac (145418518351746413323) (22663279837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt5 : (1 : Int) * 22663279837500000000 < (145418518351746413323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122755238514246413322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22663279837500000000 * (145418518351746413323 : Int) = (22663279837500000000 : Int) * 1 * (145418518351746413323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082P06AtanMagnitude) = N3.frac (22663279837500000000) (145418518351746413323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082P06AtanReduced = N3.frac (22663279837500000000) (145418518351746413323) := rfl
  have hInt14 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22663279837500000000 : Int) * 145418518351746413323 = (22663279837500000000 : Int) * 145418518351746413323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082P06AtanMagnitude) = q11EdgeS003G003082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082P06AtanIndex_exact : atIdx q11EdgeS003G003082P06AtanReduced = q11EdgeS003G003082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G003082P06AtanReduced = N3.frac (22663279837500000000) (145418518351746413323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (145418518351746413323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145418518351746413322 rfl
  have hInt12 : (1 : Int) * 145418518351746413323 ≤ (22663279837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35887720348253586677 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G003082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (145418518351746413323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145418518351746413322 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (22663279837500000000 : Int) * 8 < (3 : Int) * 145418518351746413323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254949316355239239968 rfl
  have hBridge25 : q11EdgeS003G003082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G003082P06AtanIndex]
theorem q11EdgeS003G003082P06AtanRatio_exact : (q11EdgeS003G003082P06AtanReduced - (q11EdgeS003G003082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082P06AtanReduced * ((q11EdgeS003G003082P06AtanIndex : Rat) / 4)) = q11EdgeS003G003082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G003082P06AtanReduced = N3.frac (22663279837500000000) (145418518351746413323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G003082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G003082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G003082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (581674073406985653292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22663279837500000000 : Int) * 4 - (1 : Int) * 145418518351746413323) * (581674073406985653292 : Int) = (-54765399001746413323 : Int) * 145418518351746413323 * 4 := rfl
  have hBridge16 : (q11EdgeS003G003082P06AtanReduced - ((q11EdgeS003G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-54765399001746413323) (581674073406985653292) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22663279837500000000 : Int) * (1 : Int) * (145418518351746413323 : Int) = (5665819959375000000 : Int) * 145418518351746413323 * 4 := rfl
  have hBridge22 : (q11EdgeS003G003082P06AtanReduced * ((q11EdgeS003G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (5665819959375000000) (145418518351746413323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 145418518351746413323 + (5665819959375000000 : Int) * 1) * (145418518351746413323 : Int) = (151084338311121413323 : Int) * 1 * 145418518351746413323 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082P06AtanReduced * ((q11EdgeS003G003082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (151084338311121413323) (145418518351746413323) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (581674073406985653292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (145418518351746413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (604337353244485653292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151084338311121413323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-54765399001746413323 : Int) * 145418518351746413323 * (604337353244485653292 : Int) = (-54765399001746413323 : Int) * 581674073406985653292 * (151084338311121413323 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P06AtanReduced - ((q11EdgeS003G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P06AtanReduced * ((q11EdgeS003G003082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-54765399001746413323) (604337353244485653292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082P06AtanRatio = N3.frac (-54765399001746413323) (604337353244485653292) := rfl
  have hInt35 : (604337353244485653292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (604337353244485653292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-54765399001746413323 : Int) * 604337353244485653292 = (-54765399001746413323 : Int) * 604337353244485653292 := rfl
  have hBridge38 : ((q11EdgeS003G003082P06AtanReduced - ((q11EdgeS003G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P06AtanReduced * ((q11EdgeS003G003082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082P06AtanDown_exact : rdn q11EdgeS003G003082P06AtanRatio = q11EdgeS003G003082P06AtanDown := by
  have hBridge1 : q11EdgeS003G003082P06AtanRatio = N3.frac (-54765399001746413323) (604337353244485653292) := rfl
  have hInt2 : 0 < (604337353244485653292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99638376942 : Int) * 604337353244485653292 ≤ (-54765399001746413323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492343826077995933416 rfl
  have hInt4 : (-54765399001746413323 : Int) * 1099511627776 < ((-99638376942 : Int)+1) * 604337353244485653292 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111993527166489719875 rfl
  have hBridge5 : (rdn q11EdgeS003G003082P06AtanRatio) = N3.frac (-99638376942) 1099511627776 := root129_rdn_cert (-99638376942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99638376942 : Int) * 549755813888 = (-49819188471 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082P06AtanRatio) = q11EdgeS003G003082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082P06AtanUp_exact : rup q11EdgeS003G003082P06AtanRatio = q11EdgeS003G003082P06AtanUp := by
  have hBridge1 : q11EdgeS003G003082P06AtanRatio = N3.frac (-54765399001746413323) (604337353244485653292) := rfl
  have hInt2 : 0 < (604337353244485653292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99638376941 : Int)-1) * 604337353244485653292 < (-54765399001746413323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492343826077995933415 rfl
  have hInt4 : (-54765399001746413323 : Int) * 1099511627776 ≤ (-99638376941 : Int) * 604337353244485653292 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111993527166489719876 rfl
  have hBridge5 : (rup q11EdgeS003G003082P06AtanRatio) = N3.frac (-99638376941) 1099511627776 := root129_rup_cert (-99638376941 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P06AtanUp = N3.frac (-99638376941) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99638376941 : Int) * 1099511627776 = (-99638376941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082P06AtanRatio) = q11EdgeS003G003082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082P06AtanH0 : Rat := ((968220840036090296514974502945880036927889721501390732972111208139157283020614565119331215043719323532966543219637276973 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G003082P06AtanH1 : Rat := ((3196588572192606804733537444654114493615360198800993954721467409577101795869440871050730558939561 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G003082P06AtanH2 : Rat := ((2113347876298073002481652808322945399317030744020462410142075051388979213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G003082P06AtanH3 : Rat := ((998407770191582640511698204401390036421959214951 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G003082P06AtanH4 : Rat := ((3302208440081049056581415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G003082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P06AtanP1 : Rat := ((2481951539909019317841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G003082P06AtanP2 : Rat := ((6160083446456752311618716334806116980901281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G003082P06AtanP3 : Rat := ((15289028595901395349105633823192426688515508207994387879983054321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G003082P06AtanP4 : Rat := ((37946628067310499623657998589786950620114055735470572962267383779345104236515067440961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G003082P06AtanP5 : Rat := ((94181691966016108091909625009016032876880558830402596331184635881938933707678026750581911317279477761485201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G003082P06AtanP6 : Rat := ((233754395406290592561564599972165639131166168188671758281826897648701705844610555541462344720362235998661818138368346116036771041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G003082P06AtanH6_exact : hsum (-q11EdgeS003G003082P06AtanDown ^ 2) 6 0 = q11EdgeS003G003082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge8 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (-2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082P06AtanH5_exact : hsum (-q11EdgeS003G003082P06AtanDown ^ 2) 5 1 = q11EdgeS003G003082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge8 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (-2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2481951539909019317841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH6)) = q11EdgeS003G003082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P06AtanDown ^ 2) 5 0 q11EdgeS003G003082P06AtanH6 q11EdgeS003G003082P06AtanH5 q11EdgeS003G003082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b65ee8640e8ee27c : q11EdgeS003G003082P06AtanH4 = N3.frac (3302208440081049056581415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanH4_exact : hsum (-q11EdgeS003G003082P06AtanDown ^ 2) 4 2 = q11EdgeS003G003082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge8 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (-2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P06AtanH4 = N3.frac (3302208440081049056581415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b65ee8640e8ee27c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2481951539909019317841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2481951539909019317841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH5) = N3.frac (-2481951539909019317841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2481951539909019317841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3302208440081049056581415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH5)) = N3.frac (3302208440081049056581415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3302208440081049056581415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3302208440081049056581415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH5)) = q11EdgeS003G003082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P06AtanDown ^ 2) 4 1 q11EdgeS003G003082P06AtanH5 q11EdgeS003G003082P06AtanH4 q11EdgeS003G003082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6da92c932f13e55e : q11EdgeS003G003082P06AtanH3 = N3.frac (998407770191582640511698204401390036421959214951) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanH3_exact : hsum (-q11EdgeS003G003082P06AtanDown ^ 2) 3 3 = q11EdgeS003G003082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge8 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (-2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P06AtanH3 = N3.frac (998407770191582640511698204401390036421959214951) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6da92c932f13e55e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P06AtanH4 = N3.frac (3302208440081049056581415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b65ee8640e8ee27c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2481951539909019317841 : Int) * (3302208440081049056581415 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-910657924773302250476445441579219941642058335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH4) = N3.frac (-910657924773302250476445441579219941642058335) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-910657924773302250476445441579219941642058335 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998407770191582640511698204401390036421959214951 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH4)) = N3.frac (998407770191582640511698204401390036421959214951) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998407770191582640511698204401390036421959214951 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998407770191582640511698204401390036421959214951 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH4)) = q11EdgeS003G003082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P06AtanDown ^ 2) 3 2 q11EdgeS003G003082P06AtanH4 q11EdgeS003G003082P06AtanH3 q11EdgeS003G003082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_83358e41d9cc4130 : q11EdgeS003G003082P06AtanH2 = N3.frac (2113347876298073002481652808322945399317030744020462410142075051388979213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanH2_exact : hsum (-q11EdgeS003G003082P06AtanDown ^ 2) 2 4 = q11EdgeS003G003082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge8 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (-2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P06AtanH2 = N3.frac (2113347876298073002481652808322945399317030744020462410142075051388979213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83358e41d9cc4130
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P06AtanH3 = N3.frac (998407770191582640511698204401390036421959214951) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6da92c932f13e55e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2481951539909019317841 : Int) * (998407770191582640511698204401390036421959214951 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2477999702684128809650399451675688007582163881603329769596481908240791 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH3) = N3.frac (-2477999702684128809650399451675688007582163881603329769596481908240791) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2477999702684128809650399451675688007582163881603329769596481908240791 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2113347876298073002481652808322945399317030744020462410142075051388979213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH3)) = N3.frac (2113347876298073002481652808322945399317030744020462410142075051388979213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2113347876298073002481652808322945399317030744020462410142075051388979213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2113347876298073002481652808322945399317030744020462410142075051388979213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH3)) = q11EdgeS003G003082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P06AtanDown ^ 2) 2 3 q11EdgeS003G003082P06AtanH3 q11EdgeS003G003082P06AtanH2 q11EdgeS003G003082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_55b71833b55dc935 : q11EdgeS003G003082P06AtanH1 = N3.frac (3196588572192606804733537444654114493615360198800993954721467409577101795869440871050730558939561) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanH1_exact : hsum (-q11EdgeS003G003082P06AtanDown ^ 2) 1 5 = q11EdgeS003G003082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge8 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (-2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P06AtanH1 = N3.frac (3196588572192606804733537444654114493615360198800993954721467409577101795869440871050730558939561) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55b71833b55dc935
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P06AtanH2 = N3.frac (2113347876298073002481652808322945399317030744020462410142075051388979213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83358e41d9cc4130
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2481951539909019317841 : Int) * (2113347876298073002481652808322945399317030744020462410142075051388979213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5245227015941457956116889379979497078787799758146958360566877812261112868450193710746589039133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH2) = N3.frac (-5245227015941457956116889379979497078787799758146958360566877812261112868450193710746589039133) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5245227015941457956116889379979497078787799758146958360566877812261112868450193710746589039133 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3196588572192606804733537444654114493615360198800993954721467409577101795869440871050730558939561 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH2)) = N3.frac (3196588572192606804733537444654114493615360198800993954721467409577101795869440871050730558939561) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3196588572192606804733537444654114493615360198800993954721467409577101795869440871050730558939561 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3196588572192606804733537444654114493615360198800993954721467409577101795869440871050730558939561 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH2)) = q11EdgeS003G003082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P06AtanDown ^ 2) 1 4 q11EdgeS003G003082P06AtanH2 q11EdgeS003G003082P06AtanH1 q11EdgeS003G003082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_09f8c63ca1668f6f : q11EdgeS003G003082P06AtanH0 = N3.frac (968220840036090296514974502945880036927889721501390732972111208139157283020614565119331215043719323532966543219637276973) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanH0_exact : hsum (-q11EdgeS003G003082P06AtanDown ^ 2) 0 6 = q11EdgeS003G003082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge8 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (-2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P06AtanH0 = N3.frac (968220840036090296514974502945880036927889721501390732972111208139157283020614565119331215043719323532966543219637276973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09f8c63ca1668f6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P06AtanH1 = N3.frac (3196588572192606804733537444654114493615360198800993954721467409577101795869440871050730558939561) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55b71833b55dc935
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2481951539909019317841 : Int) * (3196588572192606804733537444654114493615360198800993954721467409577101795869440871050730558939561 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2644592643069671275581045121658607229275054122877872926134741341457301429076704345916305476644997856508770461522669267 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH1) = N3.frac (-2644592643069671275581045121658607229275054122877872926134741341457301429076704345916305476644997856508770461522669267) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2644592643069671275581045121658607229275054122877872926134741341457301429076704345916305476644997856508770461522669267 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968220840036090296514974502945880036927889721501390732972111208139157283020614565119331215043719323532966543219637276973 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH1)) = N3.frac (968220840036090296514974502945880036927889721501390732972111208139157283020614565119331215043719323532966543219637276973) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968220840036090296514974502945880036927889721501390732972111208139157283020614565119331215043719323532966543219637276973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968220840036090296514974502945880036927889721501390732972111208139157283020614565119331215043719323532966543219637276973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P06AtanDown ^ 2)) * q11EdgeS003G003082P06AtanH1)) = q11EdgeS003G003082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P06AtanDown ^ 2) 0 5 q11EdgeS003G003082P06AtanH1 q11EdgeS003G003082P06AtanH0 q11EdgeS003G003082P06AtanH1_exact hBridge33
theorem q11EdgeS003G003082P06AtanP0_exact : (q11EdgeS003G003082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cedf8e1d72e2f53c : q11EdgeS003G003082P06AtanP1 = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanP1_exact : (q11EdgeS003G003082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G003082P06AtanP1 = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cedf8e1d72e2f53c
  have hBridge2 : q11EdgeS003G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge10 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2481951539909019317841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P06AtanP0 * (q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2481951539909019317841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2481951539909019317841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P06AtanP0 * (q11EdgeS003G003082P06AtanDown ^ 2)) = q11EdgeS003G003082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06AtanDown ^ 2) 0 q11EdgeS003G003082P06AtanP0 q11EdgeS003G003082P06AtanP1 q11EdgeS003G003082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_80cada555a22eca8 : q11EdgeS003G003082P06AtanP2 = N3.frac (6160083446456752311618716334806116980901281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanP2_exact : (q11EdgeS003G003082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G003082P06AtanP2 = N3.frac (6160083446456752311618716334806116980901281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80cada555a22eca8
  have hBridge2 : q11EdgeS003G003082P06AtanP1 = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cedf8e1d72e2f53c
  have hBridge3 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge10 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2481951539909019317841 : Int) * (2481951539909019317841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6160083446456752311618716334806116980901281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P06AtanP1 * (q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (6160083446456752311618716334806116980901281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6160083446456752311618716334806116980901281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6160083446456752311618716334806116980901281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P06AtanP1 * (q11EdgeS003G003082P06AtanDown ^ 2)) = q11EdgeS003G003082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06AtanDown ^ 2) 1 q11EdgeS003G003082P06AtanP1 q11EdgeS003G003082P06AtanP2 q11EdgeS003G003082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e04f2479e0e77d45 : q11EdgeS003G003082P06AtanP3 = N3.frac (15289028595901395349105633823192426688515508207994387879983054321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanP3_exact : (q11EdgeS003G003082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G003082P06AtanP3 = N3.frac (15289028595901395349105633823192426688515508207994387879983054321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e04f2479e0e77d45
  have hBridge2 : q11EdgeS003G003082P06AtanP2 = N3.frac (6160083446456752311618716334806116980901281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80cada555a22eca8
  have hBridge3 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge10 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6160083446456752311618716334806116980901281 : Int) * (2481951539909019317841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15289028595901395349105633823192426688515508207994387879983054321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P06AtanP2 * (q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (15289028595901395349105633823192426688515508207994387879983054321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15289028595901395349105633823192426688515508207994387879983054321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15289028595901395349105633823192426688515508207994387879983054321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P06AtanP2 * (q11EdgeS003G003082P06AtanDown ^ 2)) = q11EdgeS003G003082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06AtanDown ^ 2) 2 q11EdgeS003G003082P06AtanP2 q11EdgeS003G003082P06AtanP3 q11EdgeS003G003082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6b91e60f319cdf89 : q11EdgeS003G003082P06AtanP4 = N3.frac (37946628067310499623657998589786950620114055735470572962267383779345104236515067440961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanP4_exact : (q11EdgeS003G003082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G003082P06AtanP4 = N3.frac (37946628067310499623657998589786950620114055735470572962267383779345104236515067440961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6b91e60f319cdf89
  have hBridge2 : q11EdgeS003G003082P06AtanP3 = N3.frac (15289028595901395349105633823192426688515508207994387879983054321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e04f2479e0e77d45
  have hBridge3 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge10 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15289028595901395349105633823192426688515508207994387879983054321 : Int) * (2481951539909019317841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (37946628067310499623657998589786950620114055735470572962267383779345104236515067440961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P06AtanP3 * (q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (37946628067310499623657998589786950620114055735470572962267383779345104236515067440961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37946628067310499623657998589786950620114055735470572962267383779345104236515067440961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (37946628067310499623657998589786950620114055735470572962267383779345104236515067440961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P06AtanP3 * (q11EdgeS003G003082P06AtanDown ^ 2)) = q11EdgeS003G003082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06AtanDown ^ 2) 3 q11EdgeS003G003082P06AtanP3 q11EdgeS003G003082P06AtanP4 q11EdgeS003G003082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bff176b7d9d98db7 : q11EdgeS003G003082P06AtanP5 = N3.frac (94181691966016108091909625009016032876880558830402596331184635881938933707678026750581911317279477761485201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanP5_exact : (q11EdgeS003G003082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G003082P06AtanP5 = N3.frac (94181691966016108091909625009016032876880558830402596331184635881938933707678026750581911317279477761485201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bff176b7d9d98db7
  have hBridge2 : q11EdgeS003G003082P06AtanP4 = N3.frac (37946628067310499623657998589786950620114055735470572962267383779345104236515067440961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6b91e60f319cdf89
  have hBridge3 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge10 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37946628067310499623657998589786950620114055735470572962267383779345104236515067440961 : Int) * (2481951539909019317841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (94181691966016108091909625009016032876880558830402596331184635881938933707678026750581911317279477761485201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P06AtanP4 * (q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (94181691966016108091909625009016032876880558830402596331184635881938933707678026750581911317279477761485201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94181691966016108091909625009016032876880558830402596331184635881938933707678026750581911317279477761485201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (94181691966016108091909625009016032876880558830402596331184635881938933707678026750581911317279477761485201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P06AtanP4 * (q11EdgeS003G003082P06AtanDown ^ 2)) = q11EdgeS003G003082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06AtanDown ^ 2) 4 q11EdgeS003G003082P06AtanP4 q11EdgeS003G003082P06AtanP5 q11EdgeS003G003082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4a780edb53bfc8d5 : q11EdgeS003G003082P06AtanP6 = N3.frac (233754395406290592561564599972165639131166168188671758281826897648701705844610555541462344720362235998661818138368346116036771041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanP6_exact : (q11EdgeS003G003082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G003082P06AtanP6 = N3.frac (233754395406290592561564599972165639131166168188671758281826897648701705844610555541462344720362235998661818138368346116036771041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a780edb53bfc8d5
  have hBridge2 : q11EdgeS003G003082P06AtanP5 = N3.frac (94181691966016108091909625009016032876880558830402596331184635881938933707678026750581911317279477761485201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bff176b7d9d98db7
  have hBridge3 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49819188471 : Int) * (-49819188471 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2481951539909019317841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P06AtanDown ^ 2) = (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanDown) := pow_two q11EdgeS003G003082P06AtanDown
  have hBridge10 : (q11EdgeS003G003082P06AtanDown ^ 2) = N3.frac (2481951539909019317841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94181691966016108091909625009016032876880558830402596331184635881938933707678026750581911317279477761485201 : Int) * (2481951539909019317841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (233754395406290592561564599972165639131166168188671758281826897648701705844610555541462344720362235998661818138368346116036771041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P06AtanP5 * (q11EdgeS003G003082P06AtanDown ^ 2)) = N3.frac (233754395406290592561564599972165639131166168188671758281826897648701705844610555541462344720362235998661818138368346116036771041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233754395406290592561564599972165639131166168188671758281826897648701705844610555541462344720362235998661818138368346116036771041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (233754395406290592561564599972165639131166168188671758281826897648701705844610555541462344720362235998661818138368346116036771041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P06AtanP5 * (q11EdgeS003G003082P06AtanDown ^ 2)) = q11EdgeS003G003082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P06AtanDown ^ 2) 5 q11EdgeS003G003082P06AtanP5 q11EdgeS003G003082P06AtanP6 q11EdgeS003G003082P06AtanP5_exact hBridge19
def q11EdgeS003G003082P06AtanSeries : QI := ⟨((-14578429359711578468181023052607131458197110416759585315075401090697375851182922800019440148428512757376264266825570203629045394945586566432561062845578547 : Rat) / (385 * 2 ^ 507)), ((-14578429359564175662848791544793351339534810038377541235230290231641971090397852282234670504834970919278100198429770410418212883244426559776938488468112077 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS003G003082P06AtanShifted : QI := ⟨((2378438718357041585099235559300403037204861743789224904857892914379104806699666917976828651890433119414119950854814059873978597850432053249237100394374359712294380660541 : Rat) / (36716461181640625 * 2 ^ 507)), ((2378438718371099012091161455575734902646260398240726012291935186862301945146145162283805408040410475583578260857659910526637432621471284287739891530413038295376203978947 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS003G003082P06AtanPositive : QI := ⟨((21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493 : Rat) / (36716461181640625 * 2 ^ 507)), ((21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS003G003082P06AtanValue : QI := ⟨((1557118904113 : Rat) / 1099511627776), ((1557118904115 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2fafef6c765c33ab : q11EdgeS003G003082P06AtanSeries.lo = N3.frac (-14578429359711578468181023052607131458197110416759585315075401090697375851182922800019440148428512757376264266825570203629045394945586566432561062845578547) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa126b14080989af : q11EdgeS003G003082P06AtanSeries.hi = N3.frac (-14578429359564175662848791544793351339534810038377541235230290231641971090397852282234670504834970919278100198429770410418212883244426559776938488468112077) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanSeries_exact : atser q11EdgeS003G003082P06AtanRatio = q11EdgeS003G003082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082P06AtanRatio q11EdgeS003G003082P06AtanDown q11EdgeS003G003082P06AtanUp q11EdgeS003G003082P06AtanH0 q11EdgeS003G003082P06AtanP6 q11EdgeS003G003082P06AtanSeries
    q11EdgeS003G003082P06AtanDown_exact q11EdgeS003G003082P06AtanUp_exact q11EdgeS003G003082P06AtanH0_exact q11EdgeS003G003082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P06AtanDown = N3.frac (-49819188471) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G003082P06AtanUp = N3.frac (-99638376941) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P06AtanH0 = N3.frac (968220840036090296514974502945880036927889721501390732972111208139157283020614565119331215043719323532966543219637276973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09f8c63ca1668f6f
  have hBridge7 : q11EdgeS003G003082P06AtanP6 = N3.frac (233754395406290592561564599972165639131166168188671758281826897648701705844610555541462344720362235998661818138368346116036771041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a780edb53bfc8d5
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-49819188471 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49819188470 rfl
  have hBridge11 : q11EdgeS003G003082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-49819188471 : Int) * (968220840036090296514974502945880036927889721501390732972111208139157283020614565119331215043719323532966543219637276973 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-48235976511307924924053789236020342272666977871781486014550442265056185877916285197927664407736483483913485798396476649775115378283 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanH0) = N3.frac (-48235976511307924924053789236020342272666977871781486014550442265056185877916285197927664407736483483913485798396476649775115378283) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G003082P06AtanDown) = N3.frac (49819188471) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-49819188471) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (49819188471 : Int) * (233754395406290592561564599972165639131166168188671758281826897648701705844610555541462344720362235998661818138368346116036771041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11645454280670647649818857476655041329905740023010323012997289348157897031931855506116126006573298026608314021626898991575396732057853868311 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G003082P06AtanDown) * q11EdgeS003G003082P06AtanP6) = N3.frac (11645454280670647649818857476655041329905740023010323012997289348157897031931855506116126006573298026608314021626898991575396732057853868311) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11645454280670647649818857476655041329905740023010323012997289348157897031931855506116126006573298026608314021626898991575396732057853868311 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (895804175436203665370681344358080102300441540231563308692099180627530540917835038932009692813330617431408770894376845505799748619834912947 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G003082P06AtanDown) * q11EdgeS003G003082P06AtanP6) / (13 : Rat)) = N3.frac (895804175436203665370681344358080102300441540231563308692099180627530540917835038932009692813330617431408770894376845505799748619834912947) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-48235976511307924924053789236020342272666977871781486014550442265056185877916285197927664407736483483913485798396476649775115378283 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (895804175436203665370681344358080102300441540231563308692099180627530540917835038932009692813330617431408770894376845505799748619834912947 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-14578429359711578468181023052607131458197110416759585315075401090697375851182922800019440148428512757376264266825570203629045394945586566432561062845578547 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanH0) - (((-q11EdgeS003G003082P06AtanDown) * q11EdgeS003G003082P06AtanP6) / (13 : Rat))) = N3.frac (-14578429359711578468181023052607131458197110416759585315075401090697375851182922800019440148428512757376264266825570203629045394945586566432561062845578547) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-48235976511307924924053789236020342272666977871781486014550442265056185877916285197927664407736483483913485798396476649775115378283 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (895804175436203665370681344358080102300441540231563308692099180627530540917835038932009692813330617431408770894376845505799748619834912947 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-14578429359710888698965937175784796033561954695080813975089422786949682934813839601502933415448535109912798002250148018875456724774547100626123789962609357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanH0) + (((-q11EdgeS003G003082P06AtanDown) * q11EdgeS003G003082P06AtanP6) / (13 : Rat))) = N3.frac (-14578429359710888698965937175784796033561954695080813975089422786949682934813839601502933415448535109912798002250148018875456724774547100626123789962609357) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-99638376941 : Int) * 549755813888 - (-49819188471 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G003082P06AtanUp - q11EdgeS003G003082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-14578429359710888698965937175784796033561954695080813975089422786949682934813839601502933415448535109912798002250148018875456724774547100626123789962609357 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-14578429359564175662848791544793351339534810038377541235230290231641971090397852282234670504834970919278100198429770410418212883244426559776938488468112077 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanH0) + (((-q11EdgeS003G003082P06AtanDown) * q11EdgeS003G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P06AtanUp - q11EdgeS003G003082P06AtanDown)) = N3.frac (-14578429359564175662848791544793351339534810038377541235230290231641971090397852282234670504834970919278100198429770410418212883244426559776938488468112077) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G003082P06AtanSeries.lo = N3.frac (-14578429359711578468181023052607131458197110416759585315075401090697375851182922800019440148428512757376264266825570203629045394945586566432561062845578547) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fafef6c765c33ab
  have hBridge53 : q11EdgeS003G003082P06AtanSeries.hi = N3.frac (-14578429359564175662848791544793351339534810038377541235230290231641971090397852282234670504834970919278100198429770410418212883244426559776938488468112077) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa126b14080989af
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-14578429359711578468181023052607131458197110416759585315075401090697375851182922800019440148428512757376264266825570203629045394945586566432561062845578547 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-14578429359711578468181023052607131458197110416759585315075401090697375851182922800019440148428512757376264266825570203629045394945586566432561062845578547 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanH0) - (((-q11EdgeS003G003082P06AtanDown) * q11EdgeS003G003082P06AtanP6) / (13 : Rat))) = q11EdgeS003G003082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-14578429359564175662848791544793351339534810038377541235230290231641971090397852282234670504834970919278100198429770410418212883244426559776938488468112077 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-14578429359564175662848791544793351339534810038377541235230290231641971090397852282234670504834970919278100198429770410418212883244426559776938488468112077 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G003082P06AtanDown * q11EdgeS003G003082P06AtanH0) + (((-q11EdgeS003G003082P06AtanDown) * q11EdgeS003G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P06AtanUp - q11EdgeS003G003082P06AtanDown)) = q11EdgeS003G003082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_245b1448e4e417f0 : q11EdgeS003G003082P06AtanShifted.lo = N3.frac (2378438718357041585099235559300403037204861743789224904857892914379104806699666917976828651890433119414119950854814059873978597850432053249237100394374359712294380660541) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdccd3ac64deaaca : q11EdgeS003G003082P06AtanShifted.hi = N3.frac (2378438718371099012091161455575734902646260398240726012291935186862301945146145162283805408040410475583578260857659910526637432621471284287739891530413038295376203978947) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanShifted_exact : atanS q11EdgeS003G003082P06AtanReduced = q11EdgeS003G003082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082P06AtanReduced q11EdgeS003G003082P06AtanRatio q11EdgeS003G003082P06AtanIndex q11EdgeS003G003082P06AtanSeries q11EdgeS003G003082P06AtanShifted
    q11EdgeS003G003082P06AtanIndex_exact q11EdgeS003G003082P06AtanRatio_exact q11EdgeS003G003082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G003082P06AtanSeries.lo = N3.frac (-14578429359711578468181023052607131458197110416759585315075401090697375851182922800019440148428512757376264266825570203629045394945586566432561062845578547) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fafef6c765c33ab
  have hBridge9 : q11EdgeS003G003082P06AtanSeries.hi = N3.frac (-14578429359564175662848791544793351339534810038377541235230290231641971090397852282234670504834970919278100198429770410418212883244426559776938488468112077) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa126b14080989af
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-14578429359711578468181023052607131458197110416759585315075401090697375851182922800019440148428512757376264266825570203629045394945586566432561062845578547 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (2378438718357041585099235559300403037204861743789224904857892914379104806699666917976828651890433119414119950854814059873978597850432053249237100394374359712294380660541 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G003082P06AtanSeries.lo) = N3.frac (2378438718357041585099235559300403037204861743789224904857892914379104806699666917976828651890433119414119950854814059873978597850432053249237100394374359712294380660541) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-14578429359564175662848791544793351339534810038377541235230290231641971090397852282234670504834970919278100198429770410418212883244426559776938488468112077 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (2378438718371099012091161455575734902646260398240726012291935186862301945146145162283805408040410475583578260857659910526637432621471284287739891530413038295376203978947 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G003082P06AtanSeries.hi) = N3.frac (2378438718371099012091161455575734902646260398240726012291935186862301945146145162283805408040410475583578260857659910526637432621471284287739891530413038295376203978947) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G003082P06AtanShifted.lo = N3.frac (2378438718357041585099235559300403037204861743789224904857892914379104806699666917976828651890433119414119950854814059873978597850432053249237100394374359712294380660541) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_245b1448e4e417f0
  have hBridge21 : q11EdgeS003G003082P06AtanShifted.hi = N3.frac (2378438718371099012091161455575734902646260398240726012291935186862301945146145162283805408040410475583578260857659910526637432621471284287739891530413038295376203978947) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdccd3ac64deaaca
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (2378438718357041585099235559300403037204861743789224904857892914379104806699666917976828651890433119414119950854814059873978597850432053249237100394374359712294380660541 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (2378438718357041585099235559300403037204861743789224904857892914379104806699666917976828651890433119414119950854814059873978597850432053249237100394374359712294380660541 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G003082P06AtanSeries.lo) = q11EdgeS003G003082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (2378438718371099012091161455575734902646260398240726012291935186862301945146145162283805408040410475583578260857659910526637432621471284287739891530413038295376203978947 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (2378438718371099012091161455575734902646260398240726012291935186862301945146145162283805408040410475583578260857659910526637432621471284287739891530413038295376203978947 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G003082P06AtanSeries.hi) = q11EdgeS003G003082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G003082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4fec9454853903fe : q11EdgeS003G003082P06AtanPositive.lo = N3.frac (21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6508f5358f0216f2 : q11EdgeS003G003082P06AtanPositive.hi = N3.frac (21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P06AtanPositive_exact : atanP q11EdgeS003G003082P06AtanMagnitude = q11EdgeS003G003082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082P06AtanMagnitude q11EdgeS003G003082P06AtanReduced q11EdgeS003G003082P06AtanShifted q11EdgeS003G003082P06AtanPositive
    q11EdgeS003G003082P06AtanReduced_exact q11EdgeS003G003082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P06AtanMagnitude = N3.frac (145418518351746413323) (22663279837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt7 : (1 : Int) * 22663279837500000000 < (145418518351746413323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122755238514246413322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082P06AtanShifted.lo = N3.frac (2378438718357041585099235559300403037204861743789224904857892914379104806699666917976828651890433119414119950854814059873978597850432053249237100394374359712294380660541) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_245b1448e4e417f0
  have hBridge24 : q11EdgeS003G003082P06AtanShifted.hi = N3.frac (2378438718371099012091161455575734902646260398240726012291935186862301945146145162283805408040410475583578260857659910526637432621471284287739891530413038295376203978947) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdccd3ac64deaaca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (2378438718371099012091161455575734902646260398240726012291935186862301945146145162283805408040410475583578260857659910526637432621471284287739891530413038295376203978947 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P06AtanShifted.hi) = N3.frac (21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (2378438718357041585099235559300403037204861743789224904857892914379104806699666917976828651890433119414119950854814059873978597850432053249237100394374359712294380660541 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P06AtanShifted.lo) = N3.frac (21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082P06AtanPositive.lo = N3.frac (21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fec9454853903fe
  have hBridge46 : q11EdgeS003G003082P06AtanPositive.hi = N3.frac (21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6508f5358f0216f2
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P06AtanShifted.hi) = q11EdgeS003G003082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P06AtanShifted.lo) = q11EdgeS003G003082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082P06AtanValue_exact : atanI q11EdgeS003G003082P06AtanArgument = q11EdgeS003G003082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082P06AtanArgument q11EdgeS003G003082P06AtanMagnitude q11EdgeS003G003082P06AtanPositive q11EdgeS003G003082P06AtanValue
    q11EdgeS003G003082P06AtanMagnitude_exact q11EdgeS003G003082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P06AtanArgument = N3.frac (145418518351746413323) (22663279837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt7 : (0 : Int) * 22663279837500000000 ≤ (145418518351746413323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145418518351746413323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P06AtanPositive.lo = N3.frac (21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fec9454853903fe
  have hBridge10 : q11EdgeS003G003082P06AtanPositive.hi = N3.frac (21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6508f5358f0216f2
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1557118904113 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4850158020571805651448675145444962001584883486855087980763566337240659682962175059133081981191123624822694175622687805232328474063969226862512859518828649248127417581568 rfl
  have hInt13 : (21786655618464188416516453048323627469784454593591963121455166766547129347197335294581143038327828030491430112954870444719077811205873399922729956036751658702617377138493 : Int) * 1099511627776 < ((1557118904113 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10533818835385404064799836002975761553144208160197889850670359159793172245941629916819786494705764809052932940943604032396439150083563443126885127809171350751872582418431 rfl
  have hBridge14 : (rdn q11EdgeS003G003082P06AtanPositive.lo) = N3.frac (1557118904113) 1099511627776 := root129_rdn_cert (1557118904113 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1557118904115 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4922485683423624530867150531676091585644687358032026620689382785939143823758880290497157734866192491295251619888993925439378203233326260934855669342105489213279923339263 rfl
  have hInt17 : (21786655618478245843585298828878745383807095803785567846662854497265591374800983166373288954122324411540652765337200737541114781559744090149376585293528000635646190393539 : Int) * 1099511627776 ≤ (1557118904115 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10461491172533585185381360616744631969084404289020951210744542711094688105144924685455710741030695942580375496677297912189389420914206409054542317985894510786720076660736 rfl
  have hBridge18 : (rup q11EdgeS003G003082P06AtanPositive.hi) = N3.frac (1557118904115) 1099511627776 := root129_rup_cert (1557118904115 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082P06AtanValue.lo = N3.frac (1557118904113) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G003082P06AtanValue.hi = N3.frac (1557118904115) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1557118904113 : Int) * 1099511627776 = (1557118904113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082P06AtanPositive.lo) = q11EdgeS003G003082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1557118904115 : Int) * 1099511627776 = (1557118904115 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082P06AtanPositive.hi) = q11EdgeS003G003082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082P06 : EV := ⟨⟨((-673364328511 : Rat) / 1099511627776), ((-168341082127 : Rat) / 274877906944)⟩, ⟨((46267042735 : Rat) / 137438953472), ((370136341881 : Rat) / 1099511627776)⟩, ⟨((1557118904113 : Rat) / 1099511627776), ((1557118904115 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G003082P06AtU_exact : edge q11EdgeS003G003082P06U q11EdgeS003G003082Y = q11EdgeS003G003082P06 := by
  refine q11Edge082_exact q11EdgeS003G003082P06U q11EdgeS003G003082Y q11EdgeS003G003082P06LogArgument q11EdgeS003G003082P06AtanArgument q11EdgeS003G003082P06LogValue q11EdgeS003G003082P06AtanValue q11EdgeS003G003082P06
    q11EdgeS003G003082P06LogArgument_exact q11EdgeS003G003082P06AtanArgument_exact q11EdgeS003G003082P06LogValue_exact q11EdgeS003G003082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P06U = N3.frac (436255555055239239969) (315320765905721405000) := rfl
  have hBridge5 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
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
  have hInt17 : 0 < (315320765905721405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315320765905721404999 rfl
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (436255555055239239969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436255555055239239969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082P06LogValue.lo = N3.frac (46267042735) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G003082P06LogValue.hi = N3.frac (370136341881) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (46267042735 : Int) * (137438953472 : Int) = (46267042735 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.lo) = N3.frac (46267042735) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (370136341881 : Int) * (1099511627776 : Int) = (370136341881 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.hi) = N3.frac (370136341881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082P06AtanValue.lo = N3.frac (1557118904113) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G003082P06AtanValue.hi = N3.frac (1557118904115) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((46267042735 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-91171910737 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.lo) - (1 : Rat)) = N3.frac (-91171910737) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43337356074071848120389468160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (436255555055239239969 : Int) * (-91171910737 : Int) * (43337356074071848120389468160000 : Int) = (-39774252524016661090633390647153 : Int) * 315320765905721405000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.lo) - (1 : Rat))) = N3.frac (-39774252524016661090633390647153) (43337356074071848120389468160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (1557118904113 : Int) * (2166867803703592406019473408 : Int) = (661676652453267163530703125 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082P06AtanValue.lo) = N3.frac (661676652453267163530703125) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43337356074071848120389468160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43337356074071848120389468160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-39774252524016661090633390647153 : Int) * 2166867803703592406019473408 + (661676652453267163530703125 : Int) * 43337356074071848120389468160000) * (43337356074071848120389468160000 : Int) = (-26540719474951317820019328147153 : Int) * 43337356074071848120389468160000 * 2166867803703592406019473408 := rfl
  have hBridge57 : ((q11EdgeS003G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P06AtanValue.lo)) = N3.frac (-26540719474951317820019328147153) (43337356074071848120389468160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((370136341881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-729375285895 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.hi) - (1 : Rat)) = N3.frac (-729375285895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (436255555055239239969 : Int) * (-729375285895 : Int) * (69339769718514956992623149056000 : Int) = (-63638804038339406634002377187451 : Int) * 315320765905721405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.hi) - (1 : Rat))) = N3.frac (-63638804038339406634002377187451) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (1557118904115 : Int) * (2166867803703592406019473408 : Int) = (661676652454117036524609375 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082P06AtanValue.hi) = N3.frac (661676652454117036524609375) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-63638804038339406634002377187451 : Int) * 2166867803703592406019473408 + (661676652454117036524609375 : Int) * 69339769718514956992623149056000) * (69339769718514956992623149056000 : Int) = (-42465151159807661465214877187451 : Int) * 69339769718514956992623149056000 * 2166867803703592406019473408 := rfl
  have hBridge77 : ((q11EdgeS003G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P06AtanValue.hi)) = N3.frac (-42465151159807661465214877187451) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43337356074071848120389468160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-673364328511 : Int) * 43337356074071848120389468160000 ≤ (-26540719474951317820019328147153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9589672509064424496725619638272 rfl
  have hInt80 : (-26540719474951317820019328147153 : Int) * 1099511627776 < ((-673364328511 : Int)+1) * 43337356074071848120389468160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33747683565007423623663848521727 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P06AtanValue.lo))) = N3.frac (-673364328511) 1099511627776 := root129_rdn_cert (-673364328511 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69339769718514956992623149056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-673364328508 : Int)-1) * 69339769718514956992623149056000 < (-42465151159807661465214877187451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2499795316342012596279547265023 rfl
  have hInt84 : (-42465151159807661465214877187451 : Int) * 1099511627776 ≤ (-673364328508 : Int) * 69339769718514956992623149056000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66839974402172944396343601790976 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P06AtanValue.hi))) = N3.frac (-673364328508) 1099511627776 := root129_rup_cert (-673364328508 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082P06.g.lo = N3.frac (-673364328511) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-673364328511 : Int) * 1099511627776 = (-673364328511 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P06AtanValue.lo))) = q11EdgeS003G003082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082P06.g.hi = N3.frac (-168341082127) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-673364328508 : Int) * 274877906944 = (-168341082127 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P06AtanValue.hi))) = q11EdgeS003G003082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082P06.l.lo = N3.frac (46267042735) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46267042735 : Int) * 137438953472 = (46267042735 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.lo) = q11EdgeS003G003082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082P06.l.hi = N3.frac (370136341881) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (370136341881 : Int) * 1099511627776 = (370136341881 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P06LogValue.hi) = q11EdgeS003G003082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082P06.a.lo = N3.frac (1557118904113) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1557118904113 : Int) * 1099511627776 = (1557118904113 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G003082P06AtanValue.lo = q11EdgeS003G003082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082P06.a.hi = N3.frac (1557118904115) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1557118904115 : Int) * 1099511627776 = (1557118904115 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G003082P06AtanValue.hi = q11EdgeS003G003082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082P06_exact : edge (q11EdgeS003G003082X - pinnedEdge 6) q11EdgeS003G003082Y = q11EdgeS003G003082P06 := by
  rw [q11EdgeS003G003082P06U_exact]
  exact q11EdgeS003G003082P06AtU_exact

end Li2Lean.P0.Q11Data
end
