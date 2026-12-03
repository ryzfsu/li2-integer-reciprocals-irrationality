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
def q11EdgeS003G003082P04U : Rat := ((515085746531669591219 : Rat) / 315320765905721405000)
def q11EdgeS003G003082P04LogArgument : Rat := ((269935944557022878557436132974978561905961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082P04AtanArgument : Rat := ((515085746531669591219 : Rat) / 67989839512500000000)
theorem q11EdgeS003G003082P04U_exact : q11EdgeS003G003082X - pinnedEdge 4 = q11EdgeS003G003082P04U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 32 - (24 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (515085746531669591219 : Int) * 315320765905721405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G003082X - pinnedEdge 4) = N3.frac (515085746531669591219) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082P04U = N3.frac (515085746531669591219) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (515085746531669591219 : Int) * 315320765905721405000 = (515085746531669591219 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X - pinnedEdge 4) = q11EdgeS003G003082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082P04LogArgument_exact : q11EdgeS003G003082P04U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082P04LogArgument := by
  have hBridge1 : q11EdgeS003G003082P04U = N3.frac (515085746531669591219) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515085746531669591219 : Int) * (515085746531669591219 : Int) * (99427185411370758423280913475174025000000 : Int) = (265313326280087372319779882974978561905961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082P04U * q11EdgeS003G003082P04U) = N3.frac (265313326280087372319779882974978561905961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04U ^ 2) = (q11EdgeS003G003082P04U * q11EdgeS003G003082P04U) := pow_two q11EdgeS003G003082P04U
  have hBridge8 : (q11EdgeS003G003082P04U ^ 2) = N3.frac (265313326280087372319779882974978561905961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((265313326280087372319779882974978561905961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (269935944557022878557436132974978561905961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082P04U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (269935944557022878557436132974978561905961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082P04LogArgument = N3.frac (269935944557022878557436132974978561905961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269935944557022878557436132974978561905961 : Int) * 99427185411370758423280913475174025000000 = (269935944557022878557436132974978561905961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082P04U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082P04AtanArgument_exact : q11EdgeS003G003082P04U / q11EdgeS003G003082Y = q11EdgeS003G003082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G003082P04U = N3.frac (515085746531669591219) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (515085746531669591219 : Int) * 63064153181144281 * (67989839512500000000 : Int) = (515085746531669591219 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082P04U / q11EdgeS003G003082Y) = N3.frac (515085746531669591219) (67989839512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082P04AtanArgument = N3.frac (515085746531669591219) (67989839512500000000) := rfl
  have hInt10 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (515085746531669591219 : Int) * 67989839512500000000 = (515085746531669591219 : Int) * 67989839512500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082P04U / q11EdgeS003G003082Y) = q11EdgeS003G003082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082P04LogK : Int := 2
def q11EdgeS003G003082P04LogDown : Rat := ((186567253065 : Rat) / 274877906944)
def q11EdgeS003G003082P04LogUp : Rat := ((746269012261 : Rat) / 1099511627776)
def q11EdgeS003G003082P04LogY : Rat := ((-88310653879 : Rat) / 461445160009)
theorem q11EdgeS003G003082P04LogK_exact : logRed q11EdgeS003G003082P04LogArgument = q11EdgeS003G003082P04LogK := by
  have hBridge1 : q11EdgeS003G003082P04LogArgument = N3.frac (269935944557022878557436132974978561905961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-31995281705839870844197092074960227160359 : Int) * 269935944557022878557436132974978561905961 + (86864337483762326918722300231062564489593 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082P04LogArgument.num = (269935944557022878557436132974978561905961 : Int) ∧ q11EdgeS003G003082P04LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (-31995281705839870844197092074960227160359) (86864337483762326918722300231062564489593) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 269935944557022878557436132974978561905961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (269935944557022878557436132974978561905961 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 269935944557022878557436132974978561905961 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (269935944557022878557436132974978561905961 : Int) * 1 * (198854370822741516846561826950348050000000 : Int) = (269935944557022878557436132974978561905961 : Int) * 99427185411370758423280913475174025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082P04LogArgument / pow2z (1 : Int)) = N3.frac (269935944557022878557436132974978561905961) (198854370822741516846561826950348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (198854370822741516846561826950348050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198854370822741516846561826950348049999999 rfl
  have hInt41 : (4 : Int) * 198854370822741516846561826950348050000000 < (269935944557022878557436132974978561905961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14390350380102568286061091123543485717882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G003082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G003082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 269935944557022878557436132974978561905961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G003082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G003082P04LogDown_exact : rdn (q11EdgeS003G003082P04LogArgument / pow2z q11EdgeS003G003082P04LogK) = q11EdgeS003G003082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P04LogArgument = N3.frac (269935944557022878557436132974978561905961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397708741645483033693123653900696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269935944557022878557436132974978561905961 : Int) * 1 * (397708741645483033693123653900696100000000 : Int) = (269935944557022878557436132974978561905961 : Int) * 99427185411370758423280913475174025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P04LogArgument / pow2z q11EdgeS003G003082P04LogK) = N3.frac (269935944557022878557436132974978561905961) (397708741645483033693123653900696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397708741645483033693123653900696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746269012260 : Int) * 397708741645483033693123653900696100000000 ≤ (269935944557022878557436132974978561905961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202161810404080125962893406492578147572736 rfl
  have hInt18 : (269935944557022878557436132974978561905961 : Int) * 1099511627776 < ((746269012260 : Int)+1) * 397708741645483033693123653900696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195546931241402907730230247408117952427263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082P04LogArgument / pow2z q11EdgeS003G003082P04LogK)) = N3.frac (746269012260) 1099511627776 := root129_rdn_cert (746269012260 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P04LogDown = N3.frac (186567253065) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746269012260 : Int) * 274877906944 = (186567253065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082P04LogArgument / pow2z q11EdgeS003G003082P04LogK)) = q11EdgeS003G003082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P04LogUp_exact : rup (q11EdgeS003G003082P04LogArgument / pow2z q11EdgeS003G003082P04LogK) = q11EdgeS003G003082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P04LogArgument = N3.frac (269935944557022878557436132974978561905961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397708741645483033693123653900696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269935944557022878557436132974978561905961 : Int) * 1 * (397708741645483033693123653900696100000000 : Int) = (269935944557022878557436132974978561905961 : Int) * 99427185411370758423280913475174025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P04LogArgument / pow2z q11EdgeS003G003082P04LogK) = N3.frac (269935944557022878557436132974978561905961) (397708741645483033693123653900696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397708741645483033693123653900696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746269012261 : Int)-1) * 397708741645483033693123653900696100000000 < (269935944557022878557436132974978561905961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202161810404080125962893406492578147572735 rfl
  have hInt18 : (269935944557022878557436132974978561905961 : Int) * 1099511627776 ≤ (746269012261 : Int) * 397708741645483033693123653900696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195546931241402907730230247408117952427264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082P04LogArgument / pow2z q11EdgeS003G003082P04LogK)) = N3.frac (746269012261) 1099511627776 := root129_rup_cert (746269012261 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P04LogUp = N3.frac (746269012261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746269012261 : Int) * 1099511627776 = (746269012261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082P04LogArgument / pow2z q11EdgeS003G003082P04LogK)) = q11EdgeS003G003082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P04LogY_exact : logCoordinate q11EdgeS003G003082P04LogDown = q11EdgeS003G003082P04LogY := by
  have hBridge1 : q11EdgeS003G003082P04LogDown = N3.frac (186567253065) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186567253065 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-88310653879 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082P04LogDown - (1 : Rat)) = N3.frac (-88310653879) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((186567253065 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (461445160009 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082P04LogDown + (1 : Rat)) = N3.frac (461445160009) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-88310653879 : Int) * 274877906944 * (461445160009 : Int) = (-88310653879 : Int) * 274877906944 * (461445160009 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082P04LogDown - (1 : Rat)) / (q11EdgeS003G003082P04LogDown + (1 : Rat))) = N3.frac (-88310653879) (461445160009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082P04LogDown = ((q11EdgeS003G003082P04LogDown - (1 : Rat)) / (q11EdgeS003G003082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082P04LogDown = N3.frac (-88310653879) (461445160009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt23 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-88310653879 : Int) * 461445160009 = (-88310653879 : Int) * 461445160009 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082P04LogDown = q11EdgeS003G003082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082P04LogH0 : Rat := ((219378647332790432501266871443841463155017313839897775719850075953256177455727080424942701716598674579010327611138929524 : Rat) / 216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495)
def q11EdgeS003G003082P04LogH1 : Rat := ((346845897117125140035757899291755491550122351861825518180241748035684122244728606935412588020869 : Rat) / 1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895)
def q11EdgeS003G003082P04LogH2 : Rat := ((981513094332536751877469251668424083882613102579797033858397588737571744 : Rat) / 4778876087270868611659994392572584695152989248745140377873049381197863295)
def q11EdgeS003G003082P04LogH3 : Rat := ((4620346579027062411953651554848271076848901370959 : Rat) / 31420537865681417274956827552113101058070790626773)
def q11EdgeS003G003082P04LogH4 : Rat := ((2412436936949876581400660 : Rat) / 21080231933877429675128019)
def q11EdgeS003G003082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P04LogP1 : Rat := ((7798771588536537746641 : Rat) / 212931635695731612880081)
def q11EdgeS003G003082P04LogP2 : Rat := ((60820838290164712413074619225386601906782881 : Rat) / 45339881480059765187527889685588890415686566561)
def q11EdgeS003G003082P04LogP3 : Rat := ((474327825648311734532298886249708457052262981116722428905374052721 : Rat) / 9654295125799734569010089681964817565965634845949778541157675517571441)
def q11EdgeS003G003082P04LogP4 : Rat := ((3699174370318366018179961325400148018604439323027297495287688488681302609410155274660161 : Rat) / 2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721)
def q11EdgeS003G003082P04LogP5 : Rat := ((28849015980281410098249330032640841188037519978645128674569466572376002074844801330329558035513751229994269201 : Rat) / 437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401)
def q11EdgeS003G003082P04LogP6 : Rat := ((224986886184255215345673551061771222820388220196936388576140729816206707229892680215100330219530078234071342785292428516448087503841 : Rat) / 93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481)
theorem q11EdgeS003G003082P04LogH6_exact : hsum (q11EdgeS003G003082P04LogY ^ 2) 6 0 = q11EdgeS003G003082P04LogH6 := by
  have hBridge1 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt2 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge6 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge8 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082P04LogH5_exact : hsum (q11EdgeS003G003082P04LogY ^ 2) 5 1 = q11EdgeS003G003082P04LogH5 := by
  have hBridge1 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt2 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge6 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge8 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7798771588536537746641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 212931635695731612880081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH6)) = q11EdgeS003G003082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 5 0 q11EdgeS003G003082P04LogH6 q11EdgeS003G003082P04LogH5 q11EdgeS003G003082P04LogH6_exact hBridge32
theorem q11EdgeS003G003082P04LogH4_exact : hsum (q11EdgeS003G003082P04LogY ^ 2) 4 2 = q11EdgeS003G003082P04LogH4 := by
  have hBridge1 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt2 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge6 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge8 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P04LogH4 = N3.frac (2412436936949876581400660) (21080231933877429675128019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2342247992653047741680891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7798771588536537746641 : Int) * (1 : Int) * (2342247992653047741680891 : Int) = (7798771588536537746641 : Int) * 212931635695731612880081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH5) = N3.frac (7798771588536537746641) (2342247992653047741680891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2342247992653047741680891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21080231933877429675128019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2342247992653047741680891 + (7798771588536537746641 : Int) * 9) * (21080231933877429675128019 : Int) = (2412436936949876581400660 : Int) * 9 * 2342247992653047741680891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH5)) = N3.frac (2412436936949876581400660) (21080231933877429675128019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21080231933877429675128019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21080231933877429675128019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2412436936949876581400660 : Int) * 21080231933877429675128019 = (2412436936949876581400660 : Int) * 21080231933877429675128019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH5)) = q11EdgeS003G003082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 4 1 q11EdgeS003G003082P04LogH5 q11EdgeS003G003082P04LogH4 q11EdgeS003G003082P04LogH5_exact hBridge32
theorem q11EdgeS003G003082P04LogH3_exact : hsum (q11EdgeS003G003082P04LogY ^ 2) 3 3 = q11EdgeS003G003082P04LogH3 := by
  have hBridge1 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt2 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge6 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge8 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P04LogH3 = N3.frac (4620346579027062411953651554848271076848901370959) (31420537865681417274956827552113101058070790626773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P04LogH4 = N3.frac (2412436936949876581400660) (21080231933877429675128019) := rfl
  have hInt19 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21080231933877429675128019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4488648266525916753565261078873300151152970089539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7798771588536537746641 : Int) * (2412436936949876581400660 : Int) * (4488648266525916753565261078873300151152970089539 : Int) = (18814044643020808341198639424995846527990183060 : Int) * 212931635695731612880081 * 21080231933877429675128019 := rfl
  have hBridge23 : ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH4) = N3.frac (18814044643020808341198639424995846527990183060) (4488648266525916753565261078873300151152970089539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4488648266525916753565261078873300151152970089539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31420537865681417274956827552113101058070790626773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4488648266525916753565261078873300151152970089539 + (18814044643020808341198639424995846527990183060 : Int) * 7) * (31420537865681417274956827552113101058070790626773 : Int) = (4620346579027062411953651554848271076848901370959 : Int) * 7 * 4488648266525916753565261078873300151152970089539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH4)) = N3.frac (4620346579027062411953651554848271076848901370959) (31420537865681417274956827552113101058070790626773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31420537865681417274956827552113101058070790626773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31420537865681417274956827552113101058070790626773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4620346579027062411953651554848271076848901370959 : Int) * 31420537865681417274956827552113101058070790626773 = (4620346579027062411953651554848271076848901370959 : Int) * 31420537865681417274956827552113101058070790626773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH4)) = q11EdgeS003G003082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 3 2 q11EdgeS003G003082P04LogH4 q11EdgeS003G003082P04LogH3 q11EdgeS003G003082P04LogH4_exact hBridge32
theorem q11EdgeS003G003082P04LogH2_exact : hsum (q11EdgeS003G003082P04LogY ^ 2) 2 4 = q11EdgeS003G003082P04LogH2 := by
  have hBridge1 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt2 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge6 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge8 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P04LogH2 = N3.frac (981513094332536751877469251668424083882613102579797033858397588737571744) (4778876087270868611659994392572584695152989248745140377873049381197863295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P04LogH3 = N3.frac (4620346579027062411953651554848271076848901370959) (31420537865681417274956827552113101058070790626773) := rfl
  have hInt19 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31420537865681417274956827552113101058070790626773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (955775217454173722331998878514516939030597849749028075574609876239572659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7798771588536537746641 : Int) * (4620346579027062411953651554848271076848901370959 : Int) * (955775217454173722331998878514516939030597849749028075574609876239572659 : Int) = (5147575375672605909094074630781428970403050566153791656757542499599817 : Int) * 212931635695731612880081 * 31420537865681417274956827552113101058070790626773 := rfl
  have hBridge23 : ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH3) = N3.frac (5147575375672605909094074630781428970403050566153791656757542499599817) (955775217454173722331998878514516939030597849749028075574609876239572659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (955775217454173722331998878514516939030597849749028075574609876239572659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4778876087270868611659994392572584695152989248745140377873049381197863295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 955775217454173722331998878514516939030597849749028075574609876239572659 + (5147575375672605909094074630781428970403050566153791656757542499599817 : Int) * 5) * (4778876087270868611659994392572584695152989248745140377873049381197863295 : Int) = (981513094332536751877469251668424083882613102579797033858397588737571744 : Int) * 5 * 955775217454173722331998878514516939030597849749028075574609876239572659 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH3)) = N3.frac (981513094332536751877469251668424083882613102579797033858397588737571744) (4778876087270868611659994392572584695152989248745140377873049381197863295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4778876087270868611659994392572584695152989248745140377873049381197863295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4778876087270868611659994392572584695152989248745140377873049381197863295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (981513094332536751877469251668424083882613102579797033858397588737571744 : Int) * 4778876087270868611659994392572584695152989248745140377873049381197863295 = (981513094332536751877469251668424083882613102579797033858397588737571744 : Int) * 4778876087270868611659994392572584695152989248745140377873049381197863295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH3)) = q11EdgeS003G003082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 2 3 q11EdgeS003G003082P04LogH3 q11EdgeS003G003082P04LogH2 q11EdgeS003G003082P04LogH3_exact hBridge32
theorem q11EdgeS003G003082P04LogH1_exact : hsum (q11EdgeS003G003082P04LogY ^ 2) 1 5 = q11EdgeS003G003082P04LogH1 := by
  have hBridge1 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt2 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge6 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge8 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P04LogH1 = N3.frac (346845897117125140035757899291755491550122351861825518180241748035684122244728606935412588020869) (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P04LogH2 = N3.frac (981513094332536751877469251668424083882613102579797033858397588737571744) (4778876087270868611659994392572584695152989248745140377873049381197863295) := rfl
  have hInt19 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4778876087270868611659994392572584695152989248745140377873049381197863295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7798771588536537746641 : Int) * (981513094332536751877469251668424083882613102579797033858397588737571744 : Int) * (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 : Int) = (7654596433857170268439627394036982020546592579253802610878531214691803529355134055419832511904 : Int) * 212931635695731612880081 * 4778876087270868611659994392572584695152989248745140377873049381197863295 := rfl
  have hBridge23 : ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH2) = N3.frac (7654596433857170268439627394036982020546592579253802610878531214691803529355134055419832511904) (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 + (7654596433857170268439627394036982020546592579253802610878531214691803529355134055419832511904 : Int) * 3) * (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 : Int) = (346845897117125140035757899291755491550122351861825518180241748035684122244728606935412588020869 : Int) * 3 * 1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH2)) = N3.frac (346845897117125140035757899291755491550122351861825518180241748035684122244728606935412588020869) (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346845897117125140035757899291755491550122351861825518180241748035684122244728606935412588020869 : Int) * 1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 = (346845897117125140035757899291755491550122351861825518180241748035684122244728606935412588020869 : Int) * 1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH2)) = q11EdgeS003G003082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 1 4 q11EdgeS003G003082P04LogH2 q11EdgeS003G003082P04LogH1 q11EdgeS003G003082P04LogH2_exact hBridge32
theorem q11EdgeS003G003082P04LogH0_exact : hsum (q11EdgeS003G003082P04LogY ^ 2) 0 6 = q11EdgeS003G003082P04LogH0 := by
  have hBridge1 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt2 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge6 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge8 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P04LogH0 = N3.frac (219378647332790432501266871443841463155017313839897775719850075953256177455727080424942701716598674579010327611138929524) (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P04LogH1 = N3.frac (346845897117125140035757899291755491550122351861825518180241748035684122244728606935412588020869) (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895) := rfl
  have hInt19 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7798771588536537746641 : Int) * (346845897117125140035757899291755491550122351861825518180241748035684122244728606935412588020869 : Int) * (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 : Int) = (2704971928037502566422288449729905167594682576889183715773238002065287229084609089546764112020419582872315123142651029 : Int) * 212931635695731612880081 * 1017573902049803909301954815693155528588727277847715146708089650462976956146120418639978266526895 := rfl
  have hBridge23 : ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH1) = N3.frac (2704971928037502566422288449729905167594682576889183715773238002065287229084609089546764112020419582872315123142651029) (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 + (2704971928037502566422288449729905167594682576889183715773238002065287229084609089546764112020419582872315123142651029 : Int) * 1) * (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 : Int) = (219378647332790432501266871443841463155017313839897775719850075953256177455727080424942701716598674579010327611138929524 : Int) * 1 * 216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH1)) = N3.frac (219378647332790432501266871443841463155017313839897775719850075953256177455727080424942701716598674579010327611138929524) (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219378647332790432501266871443841463155017313839897775719850075953256177455727080424942701716598674579010327611138929524 : Int) * 216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 = (219378647332790432501266871443841463155017313839897775719850075953256177455727080424942701716598674579010327611138929524 : Int) * 216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P04LogY ^ 2) * q11EdgeS003G003082P04LogH1)) = q11EdgeS003G003082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 0 5 q11EdgeS003G003082P04LogH1 q11EdgeS003G003082P04LogH0 q11EdgeS003G003082P04LogH1_exact hBridge32
theorem q11EdgeS003G003082P04LogP0_exact : (q11EdgeS003G003082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P04LogP0 := by
  have hBridge1 : q11EdgeS003G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082P04LogP1_exact : (q11EdgeS003G003082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P04LogP1 := by
  have hBridge1 : q11EdgeS003G003082P04LogP1 = N3.frac (7798771588536537746641) (212931635695731612880081) := rfl
  have hBridge2 : q11EdgeS003G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt4 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge8 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge10 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7798771588536537746641 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 1 * 212931635695731612880081 := rfl
  have hBridge15 : (q11EdgeS003G003082P04LogP0 * (q11EdgeS003G003082P04LogY ^ 2)) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7798771588536537746641 : Int) * 212931635695731612880081 = (7798771588536537746641 : Int) * 212931635695731612880081 := rfl
  have hBridge19 : (q11EdgeS003G003082P04LogP0 * (q11EdgeS003G003082P04LogY ^ 2)) = q11EdgeS003G003082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 0 q11EdgeS003G003082P04LogP0 q11EdgeS003G003082P04LogP1 q11EdgeS003G003082P04LogP0_exact hBridge19
theorem q11EdgeS003G003082P04LogP2_exact : (q11EdgeS003G003082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P04LogP2 := by
  have hBridge1 : q11EdgeS003G003082P04LogP2 = N3.frac (60820838290164712413074619225386601906782881) (45339881480059765187527889685588890415686566561) := rfl
  have hBridge2 : q11EdgeS003G003082P04LogP1 = N3.frac (7798771588536537746641) (212931635695731612880081) := rfl
  have hBridge3 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt4 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge8 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge10 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge9.trans hBridge8
  have hInt11 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45339881480059765187527889685588890415686566561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7798771588536537746641 : Int) * (7798771588536537746641 : Int) * (45339881480059765187527889685588890415686566561 : Int) = (60820838290164712413074619225386601906782881 : Int) * 212931635695731612880081 * 212931635695731612880081 := rfl
  have hBridge15 : (q11EdgeS003G003082P04LogP1 * (q11EdgeS003G003082P04LogY ^ 2)) = N3.frac (60820838290164712413074619225386601906782881) (45339881480059765187527889685588890415686566561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45339881480059765187527889685588890415686566561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45339881480059765187527889685588890415686566561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60820838290164712413074619225386601906782881 : Int) * 45339881480059765187527889685588890415686566561 = (60820838290164712413074619225386601906782881 : Int) * 45339881480059765187527889685588890415686566561 := rfl
  have hBridge19 : (q11EdgeS003G003082P04LogP1 * (q11EdgeS003G003082P04LogY ^ 2)) = q11EdgeS003G003082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 1 q11EdgeS003G003082P04LogP1 q11EdgeS003G003082P04LogP2 q11EdgeS003G003082P04LogP1_exact hBridge19
theorem q11EdgeS003G003082P04LogP3_exact : (q11EdgeS003G003082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P04LogP3 := by
  have hBridge1 : q11EdgeS003G003082P04LogP3 = N3.frac (474327825648311734532298886249708457052262981116722428905374052721) (9654295125799734569010089681964817565965634845949778541157675517571441) := rfl
  have hBridge2 : q11EdgeS003G003082P04LogP2 = N3.frac (60820838290164712413074619225386601906782881) (45339881480059765187527889685588890415686566561) := rfl
  have hBridge3 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt4 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge8 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge10 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge9.trans hBridge8
  have hInt11 : (45339881480059765187527889685588890415686566561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9654295125799734569010089681964817565965634845949778541157675517571441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60820838290164712413074619225386601906782881 : Int) * (7798771588536537746641 : Int) * (9654295125799734569010089681964817565965634845949778541157675517571441 : Int) = (474327825648311734532298886249708457052262981116722428905374052721 : Int) * 45339881480059765187527889685588890415686566561 * 212931635695731612880081 := rfl
  have hBridge15 : (q11EdgeS003G003082P04LogP2 * (q11EdgeS003G003082P04LogY ^ 2)) = N3.frac (474327825648311734532298886249708457052262981116722428905374052721) (9654295125799734569010089681964817565965634845949778541157675517571441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9654295125799734569010089681964817565965634845949778541157675517571441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9654295125799734569010089681964817565965634845949778541157675517571441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (474327825648311734532298886249708457052262981116722428905374052721 : Int) * 9654295125799734569010089681964817565965634845949778541157675517571441 = (474327825648311734532298886249708457052262981116722428905374052721 : Int) * 9654295125799734569010089681964817565965634845949778541157675517571441 := rfl
  have hBridge19 : (q11EdgeS003G003082P04LogP2 * (q11EdgeS003G003082P04LogY ^ 2)) = q11EdgeS003G003082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 2 q11EdgeS003G003082P04LogP2 q11EdgeS003G003082P04LogP3 q11EdgeS003G003082P04LogP2_exact hBridge19
theorem q11EdgeS003G003082P04LogP4_exact : (q11EdgeS003G003082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P04LogP4 := by
  have hBridge1 : q11EdgeS003G003082P04LogP4 = N3.frac (3699174370318366018179961325400148018604439323027297495287688488681302609410155274660161) (2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721) := rfl
  have hBridge2 : q11EdgeS003G003082P04LogP3 = N3.frac (474327825648311734532298886249708457052262981116722428905374052721) (9654295125799734569010089681964817565965634845949778541157675517571441) := rfl
  have hBridge3 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt4 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge8 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge10 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge9.trans hBridge8
  have hInt11 : (9654295125799734569010089681964817565965634845949778541157675517571441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (474327825648311734532298886249708457052262981116722428905374052721 : Int) * (7798771588536537746641 : Int) * (2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721 : Int) = (3699174370318366018179961325400148018604439323027297495287688488681302609410155274660161 : Int) * 9654295125799734569010089681964817565965634845949778541157675517571441 * 212931635695731612880081 := rfl
  have hBridge15 : (q11EdgeS003G003082P04LogP3 * (q11EdgeS003G003082P04LogY ^ 2)) = N3.frac (3699174370318366018179961325400148018604439323027297495287688488681302609410155274660161) (2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3699174370318366018179961325400148018604439323027297495287688488681302609410155274660161 : Int) * 2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721 = (3699174370318366018179961325400148018604439323027297495287688488681302609410155274660161 : Int) * 2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721 := rfl
  have hBridge19 : (q11EdgeS003G003082P04LogP3 * (q11EdgeS003G003082P04LogY ^ 2)) = q11EdgeS003G003082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 3 q11EdgeS003G003082P04LogP3 q11EdgeS003G003082P04LogP4 q11EdgeS003G003082P04LogP3_exact hBridge19
theorem q11EdgeS003G003082P04LogP5_exact : (q11EdgeS003G003082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P04LogP5 := by
  have hBridge1 : q11EdgeS003G003082P04LogP5 = N3.frac (28849015980281410098249330032640841188037519978645128674569466572376002074844801330329558035513751229994269201) (437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401) := rfl
  have hBridge2 : q11EdgeS003G003082P04LogP4 = N3.frac (3699174370318366018179961325400148018604439323027297495287688488681302609410155274660161) (2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721) := rfl
  have hBridge3 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt4 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge8 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge10 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge9.trans hBridge8
  have hInt11 : (2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3699174370318366018179961325400148018604439323027297495287688488681302609410155274660161 : Int) * (7798771588536537746641 : Int) * (437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401 : Int) = (28849015980281410098249330032640841188037519978645128674569466572376002074844801330329558035513751229994269201 : Int) * 2055704852625866483438292556955869754724701571409525548905231617096923143729536199272683366721 * 212931635695731612880081 := rfl
  have hBridge15 : (q11EdgeS003G003082P04LogP4 * (q11EdgeS003G003082P04LogY ^ 2)) = N3.frac (28849015980281410098249330032640841188037519978645128674569466572376002074844801330329558035513751229994269201) (437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28849015980281410098249330032640841188037519978645128674569466572376002074844801330329558035513751229994269201 : Int) * 437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401 = (28849015980281410098249330032640841188037519978645128674569466572376002074844801330329558035513751229994269201 : Int) * 437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401 := rfl
  have hBridge19 : (q11EdgeS003G003082P04LogP4 * (q11EdgeS003G003082P04LogY ^ 2)) = q11EdgeS003G003082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 4 q11EdgeS003G003082P04LogP4 q11EdgeS003G003082P04LogP5 q11EdgeS003G003082P04LogP4_exact hBridge19
theorem q11EdgeS003G003082P04LogP6_exact : (q11EdgeS003G003082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P04LogP6 := by
  have hBridge1 : q11EdgeS003G003082P04LogP6 = N3.frac (224986886184255215345673551061771222820388220196936388576140729816206707229892680215100330219530078234071342785292428516448087503841) (93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481) := rfl
  have hBridge2 : q11EdgeS003G003082P04LogP5 = N3.frac (28849015980281410098249330032640841188037519978645128674569466572376002074844801330329558035513751229994269201) (437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401) := rfl
  have hBridge3 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hInt4 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge8 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge10 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge9.trans hBridge8
  have hInt11 : (437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28849015980281410098249330032640841188037519978645128674569466572376002074844801330329558035513751229994269201 : Int) * (7798771588536537746641 : Int) * (93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481 : Int) = (224986886184255215345673551061771222820388220196936388576140729816206707229892680215100330219530078234071342785292428516448087503841 : Int) * 437724596777278646333019359584063753509944709622239579806215834244830081265944386536153409302178292921490934319184401 * 212931635695731612880081 := rfl
  have hBridge15 : (q11EdgeS003G003082P04LogP5 * (q11EdgeS003G003082P04LogY ^ 2)) = N3.frac (224986886184255215345673551061771222820388220196936388576140729816206707229892680215100330219530078234071342785292428516448087503841) (93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (224986886184255215345673551061771222820388220196936388576140729816206707229892680215100330219530078234071342785292428516448087503841 : Int) * 93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481 = (224986886184255215345673551061771222820388220196936388576140729816206707229892680215100330219530078234071342785292428516448087503841 : Int) * 93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481 := rfl
  have hBridge19 : (q11EdgeS003G003082P04LogP5 * (q11EdgeS003G003082P04LogY ^ 2)) = q11EdgeS003G003082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04LogY ^ 2) 5 q11EdgeS003G003082P04LogP5 q11EdgeS003G003082P04LogP6 q11EdgeS003G003082P04LogP5_exact hBridge19
def q11EdgeS003G003082P04LogPositive : QI := ⟨((549073630821 : Rat) / 549755813888), ((549073631877 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082P04LogPositive_exact : logPos q11EdgeS003G003082P04LogArgument q11EdgeS003G003082P04LogK = q11EdgeS003G003082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082P04LogArgument q11EdgeS003G003082P04LogK q11EdgeS003G003082P04LogDown q11EdgeS003G003082P04LogUp q11EdgeS003G003082P04LogY q11EdgeS003G003082P04LogH0 q11EdgeS003G003082P04LogP6 q11EdgeS003G003082P04LogPositive
    q11EdgeS003G003082P04LogDown_exact q11EdgeS003G003082P04LogUp_exact q11EdgeS003G003082P04LogY_exact q11EdgeS003G003082P04LogH0_exact q11EdgeS003G003082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P04LogDown = N3.frac (186567253065) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G003082P04LogUp = N3.frac (746269012261) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P04LogY = N3.frac (-88310653879) (461445160009) := rfl
  have hBridge7 : q11EdgeS003G003082P04LogH0 = N3.frac (219378647332790432501266871443841463155017313839897775719850075953256177455727080424942701716598674579010327611138929524) (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495) := rfl
  have hBridge8 : q11EdgeS003G003082P04LogP6 = N3.frac (224986886184255215345673551061771222820388220196936388576140729816206707229892680215100330219530078234071342785292428516448087503841) (93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (186567253065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186567253064 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (461445160009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461445160008 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-88310653879 : Int) * 1 < (0 : Int) * 461445160009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88310653878 rfl
  have hBridge16 : q11EdgeS003G003082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082P04LogY) = N3.frac (88310653879) (461445160009) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88310653879) (461445160009))
  have hInt18 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-88310653879 : Int) * (219378647332790432501266871443841463155017313839897775719850075953256177455727080424942701716598674579010327611138929524 : Int) * (99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 : Int) = (-19373471793049262411862090913086272438831665324767528892337650127279867270311317045694311169701684699897137080033686910176538223596 : Int) * 461445160009 * 216673675404752929934844582994111557987422631263008592004076837951190890226642471335395937604578254996138012487996278495 := rfl
  have hBridge22 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0) = N3.frac (-19373471793049262411862090913086272438831665324767528892337650127279867270311317045694311169701684699897137080033686910176538223596) (99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19373471793049262411862090913086272438831665324767528892337650127279867270311317045694311169701684699897137080033686910176538223596 : Int) * (99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 : Int) = (-38746943586098524823724181826172544877663330649535057784675300254559734540622634091388622339403369399794274160067373820353076447192 : Int) * 1 * 99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) = N3.frac (-38746943586098524823724181826172544877663330649535057784675300254559734540622634091388622339403369399794274160067373820353076447192) (99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43009187350457163291368759529043743943410232329876470715221165509994152327764685979606360517784651130234382071240010842079682705087189785813204531308329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88310653879 : Int) * (224986886184255215345673551061771222820388220196936388576140729816206707229892680215100330219530078234071342785292428516448087503841 : Int) * (43009187350457163291368759529043743943410232329876470715221165509994152327764685979606360517784651130234382071240010842079682705087189785813204531308329 : Int) = (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239 : Int) * 461445160009 * 93205414376040512727415745165681231193147851521810609198988824646472081115655080767485923551299742353506718740008997761336583799546538816481 := rfl
  have hBridge32 : ((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) = N3.frac (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239) (43009187350457163291368759529043743943410232329876470715221165509994152327764685979606360517784651130234382071240010842079682705087189785813204531308329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (461445160009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-88310653879 : Int) * (-88310653879 : Int) * (212931635695731612880081 : Int) = (7798771588536537746641 : Int) * 461445160009 * 461445160009 := rfl
  have hBridge37 : (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) = N3.frac (7798771588536537746641) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082P04LogY ^ 2) = (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogY) := pow_two q11EdgeS003G003082P04LogY
  have hBridge39 : (q11EdgeS003G003082P04LogY ^ 2) = N3.frac (7798771588536537746641) (212931635695731612880081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 212931635695731612880081 - (7798771588536537746641 : Int) * 1) * (212931635695731612880081 : Int) = (205132864107195075133440 : Int) * 1 * 212931635695731612880081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2)) = N3.frac (205132864107195075133440) (212931635695731612880081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (43009187350457163291368759529043743943410232329876470715221165509994152327764685979606360517784651130234382071240010842079682705087189785813204531308329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (212931635695731612880081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (41433945478769826610333037503806475087364101339972487172466112365603997575048133471015790776955489290609306905538461346942770653445809973908569283624960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (205132864107195075133440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239 : Int) * 212931635695731612880081 * (41433945478769826610333037503806475087364101339972487172466112365603997575048133471015790776955489290609306905538461346942770653445809973908569283624960 : Int) = (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239 : Int) * 43009187350457163291368759529043743943410232329876470715221165509994152327764685979606360517784651130234382071240010842079682705087189785813204531308329 * (205132864107195075133440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))) = N3.frac (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239) (41433945478769826610333037503806475087364101339972487172466112365603997575048133471015790776955489290609306905538461346942770653445809973908569283624960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (41433945478769826610333037503806475087364101339972487172466112365603997575048133471015790776955489290609306905538461346942770653445809973908569283624960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (20716972739384913305166518751903237543682050669986243586233056182801998787524066735507895388477744645304653452769230673471385326722904986954284641812480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239 : Int) * (20716972739384913305166518751903237543682050669986243586233056182801998787524066735507895388477744645304653452769230673471385326722904986954284641812480 : Int) = (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239 : Int) * 1 * 41433945478769826610333037503806475087364101339972487172466112365603997575048133471015790776955489290609306905538461346942770653445809973908569283624960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2)))) = N3.frac (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239) (20716972739384913305166518751903237543682050669986243586233056182801998787524066735507895388477744645304653452769230673471385326722904986954284641812480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G003082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G003082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G003082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G003082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((746269012261 : Int) * 274877906944 - (186567253065 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G003082P04LogUp - q11EdgeS003G003082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746269012260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (186567253065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (746269012260 : Int) = (1 : Int) * 1099511627776 * (186567253065 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082P04LogUp - q11EdgeS003G003082P04LogDown) / q11EdgeS003G003082P04LogDown) = N3.frac (1) (746269012260) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20716972739384913305166518751903237543682050669986243586233056182801998787524066735507895388477744645304653452769230673471385326722904986954284641812480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (75962233377744682118943902090311870993500852456616226482854539336940662220921578030195616424418397032783729326820512469395079531317318285499043686645760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-38746943586098524823724181826172544877663330649535057784675300254559734540622634091388622339403369399794274160067373820353076447192 : Int) * 20716972739384913305166518751903237543682050669986243586233056182801998787524066735507895388477744645304653452769230673471385326722904986954284641812480 - (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239 : Int) * 99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455) * (75962233377744682118943902090311870993500852456616226482854539336940662220921578030195616424418397032783729326820512469395079531317318285499043686645760 : Int) = (-29438042714393904277663115149746108653455809892617440774875279588740235813812289352776061458756595189505360922217518071566134741921693279986555771192767 : Int) * 99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 * 20716972739384913305166518751903237543682050669986243586233056182801998787524066735507895388477744645304653452769230673471385326722904986954284641812480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))))) = N3.frac (-29438042714393904277663115149746108653455809892617440774875279588740235813812289352776061458756595189505360922217518071566134741921693279986555771192767) (75962233377744682118943902090311870993500852456616226482854539336940662220921578030195616424418397032783729326820512469395079531317318285499043686645760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (75962233377744682118943902090311870993500852456616226482854539336940662220921578030195616424418397032783729326820512469395079531317318285499043686645760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7244323098921268665213003357917010402059636350309012077603773053831163618175657084483682291452254966047642643625308272304065659648639515447525376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29438042714393904277663115149746108653455809892617440774875279588740235813812289352776061458756595189505360922217518071566134741921693279986555771192767 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 75962233377744682118943902090311870993500852456616226482854539336940662220921578030195616424418397032783729326820512469395079531317318285499043686645760) * (7244323098921268665213003357917010402059636350309012077603773053831163618175657084483682291452254966047642643625308272304065659648639515447525376000000000000000000000 : Int) = (7235333735966366825984658013904776540024956310858709595922000885771619150788196804400411808887251139917323225488551627975970703801233056210254338738129170290615172209 : Int) * 75962233377744682118943902090311870993500852456616226482854539336940662220921578030195616424418397032783729326820512469395079531317318285499043686645760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))))) + ((q11EdgeS003G003082P04LogK : Rat) * L2.lo)) = N3.frac (7235333735966366825984658013904776540024956310858709595922000885771619150788196804400411808887251139917323225488551627975970703801233056210254338738129170290615172209) (7244323098921268665213003357917010402059636350309012077603773053831163618175657084483682291452254966047642643625308272304065659648639515447525376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20716972739384913305166518751903237543682050669986243586233056182801998787524066735507895388477744645304653452769230673471385326722904986954284641812480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (227886700133234046356831706270935612980502557369848679448563618010821986662764734090586849273255191098351187980461537408185238593951954856497131059937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-38746943586098524823724181826172544877663330649535057784675300254559734540622634091388622339403369399794274160067373820353076447192 : Int) * 20716972739384913305166518751903237543682050669986243586233056182801998787524066735507895388477744645304653452769230673471385326722904986954284641812480 + (19868739033131729341792386307940911407173890298220486627727813628393485806897339364791356531275524824958865897704723466515396514023207634049239 : Int) * 99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455) * (227886700133234046356831706270935612980502557369848679448563618010821986662764734090586849273255191098351187980461537408185238593951954856497131059937280 : Int) = (-88314127706069454104091299929805827185667378720026735763775132956208807616780180306586718350859941880454536617557504465194487962426356531449099364495043 : Int) * 99983018816884343592895924544264688180302518092666805500063034468718044072736189460196974333313193047654908849570682921921800706455 * 20716972739384913305166518751903237543682050669986243586233056182801998787524066735507895388477744645304653452769230673471385326722904986954284641812480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))))) = N3.frac (-88314127706069454104091299929805827185667378720026735763775132956208807616780180306586718350859941880454536617557504465194487962426356531449099364495043) (227886700133234046356831706270935612980502557369848679448563618010821986662764734090586849273255191098351187980461537408185238593951954856497131059937280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (227886700133234046356831706270935612980502557369848679448563618010821986662764734090586849273255191098351187980461537408185238593951954856497131059937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746269012260 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45577340026646809271366341254187122596100511473969735889712723602164397332552946818117369854651038219670237596092307481637047718790390971299426211987456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-88314127706069454104091299929805827185667378720026735763775132956208807616780180306586718350859941880454536617557504465194487962426356531449099364495043 : Int) * 746269012260 + (1 : Int) * 227886700133234046356831706270935612980502557369848679448563618010821986662764734090586849273255191098351187980461537408185238593951954856497131059937280) * (45577340026646809271366341254187122596100511473969735889712723602164397332552946818117369854651038219670237596092307481637047718790390971299426211987456 : Int) = (-17662825541152817214279753906907524173652686333857501881061593385617219136300865965767123072274430203862678833916476906834059609652910082395966870787623 : Int) * 227886700133234046356831706270935612980502557369848679448563618010821986662764734090586849273255191098351187980461537408185238593951954856497131059937280 * 746269012260 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))))) + ((q11EdgeS003G003082P04LogUp - q11EdgeS003G003082P04LogDown) / q11EdgeS003G003082P04LogDown)) = N3.frac (-17662825541152817214279753906907524173652686333857501881061593385617219136300865965767123072274430203862678833916476906834059609652910082395966870787623) (45577340026646809271366341254187122596100511473969735889712723602164397332552946818117369854651038219670237596092307481637047718790390971299426211987456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45577340026646809271366341254187122596100511473969735889712723602164397332552946818117369854651038219670237596092307481637047718790390971299426211987456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21732969296763805995639010073751031206178909050927036232811319161493490854526971253451046874356764898142927930875924816912196978945918546342576128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17662825541152817214279753906907524173652686333857501881061593385617219136300865965767123072274430203862678833916476906834059609652910082395966870787623 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 45577340026646809271366341254187122596100511473969735889712723602164397332552946818117369854651038219670237596092307481637047718790390971299426211987456) * (21732969296763805995639010073751031206178909050927036232811319161493490854526971253451046874356764898142927930875924816912196978945918546342576128000000000000000000000 : Int) = (21706001249614496096587849823247301305943862827258696779526149461444868926862353614486999452180472522361972413092917005388331628297224530912200264141871060916190825133 : Int) * 45577340026646809271366341254187122596100511473969735889712723602164397332552946818117369854651038219670237596092307481637047718790390971299426211987456 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))))) + ((q11EdgeS003G003082P04LogUp - q11EdgeS003G003082P04LogDown) / q11EdgeS003G003082P04LogDown)) + ((q11EdgeS003G003082P04LogK : Rat) * L2.hi)) = N3.frac (21706001249614496096587849823247301305943862827258696779526149461444868926862353614486999452180472522361972413092917005388331628297224530912200264141871060916190825133) (21732969296763805995639010073751031206178909050927036232811319161493490854526971253451046874356764898142927930875924816912196978945918546342576128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7244323098921268665213003357917010402059636350309012077603773053831163618175657084483682291452254966047642643625308272304065659648639515447525376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1098147261642 : Int) * 7244323098921268665213003357917010402059636350309012077603773053831163618175657084483682291452254966047642643625308272304065659648639515447525376000000000000000000000 ≤ (7235333735966366825984658013904776540024956310858709595922000885771619150788196804400411808887251139917323225488551627975970703801233056210254338738129170290615172209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4708716370877764724008301271357834145378998624181829293746625964210374744365111883332589753393136911130126609674554623660248630182303889220470431182586971920147677184 rfl
  have hInt115 : (7235333735966366825984658013904776540024956310858709595922000885771619150788196804400411808887251139917323225488551627975970703801233056210254338738129170290615172209 : Int) * 1099511627776 < ((1098147261642 : Int)+1) * 7244323098921268665213003357917010402059636350309012077603773053831163618175657084483682291452254966047642643625308272304065659648639515447525376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2535606728043503941204702086559176256680637726127182783857147089620788873810545201151092538059118054917516033950753648643817029466335626227054944817413028079852322815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))))) + ((q11EdgeS003G003082P04LogK : Rat) * L2.lo))) = N3.frac (1098147261642) 1099511627776 := root129_rdn_cert (1098147261642 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21732969296763805995639010073751031206178909050927036232811319161493490854526971253451046874356764898142927930875924816912196978945918546342576128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1098147263754 : Int)-1) * 21732969296763805995639010073751031206178909050927036232811319161493490854526971253451046874356764898142927930875924816912196978945918546342576128000000000000000000000 < (21706001249614496096587849823247301305943862827258696779526149461444868926862353614486999452180472522361972413092917005388331628297224530912200264141871060916190825133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2390503608190115307176497069983040422296232797566368390258283838465459843362159448747060762278789802525109095119260744772525292916041836028325602269028055421401694207 rfl
  have hInt119 : (21706001249614496096587849823247301305943862827258696779526149461444868926862353614486999452180472522361972413092917005388331628297224530912200264141871060916190825133 : Int) * 1099511627776 ≤ (1098147263754 : Int) * 21732969296763805995639010073751031206178909050927036232811319161493490854526971253451046874356764898142927930875924816912196978945918546342576128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19342465688573690688462513003767990783882676253360667842553035323028031011164811804703986112077975095617818835756664072139671686029876710314250525730971944578598305792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))))) + ((q11EdgeS003G003082P04LogUp - q11EdgeS003G003082P04LogDown) / q11EdgeS003G003082P04LogDown)) + ((q11EdgeS003G003082P04LogK : Rat) * L2.hi))) = N3.frac (1098147263754) 1099511627776 := root129_rup_cert (1098147263754 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082P04LogPositive.lo = N3.frac (549073630821) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G003082P04LogPositive.hi = N3.frac (549073631877) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1098147261642 : Int) * 549755813888 = (549073630821 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))))) + ((q11EdgeS003G003082P04LogK : Rat) * L2.lo))) = q11EdgeS003G003082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1098147263754 : Int) * 549755813888 = (549073631877 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082P04LogY * q11EdgeS003G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P04LogY) * q11EdgeS003G003082P04LogP6) / ((1 : Rat) - (q11EdgeS003G003082P04LogY ^ 2))))) + ((q11EdgeS003G003082P04LogUp - q11EdgeS003G003082P04LogDown) / q11EdgeS003G003082P04LogDown)) + ((q11EdgeS003G003082P04LogK : Rat) * L2.hi))) = q11EdgeS003G003082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082P04LogValue : QI := ⟨((549073630821 : Rat) / 549755813888), ((549073631877 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082P04LogValue_exact : logI q11EdgeS003G003082P04LogArgument = q11EdgeS003G003082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082P04LogArgument q11EdgeS003G003082P04LogK q11EdgeS003G003082P04LogPositive q11EdgeS003G003082P04LogValue q11EdgeS003G003082P04LogK_exact q11EdgeS003G003082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P04LogArgument = N3.frac (269935944557022878557436132974978561905961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (269935944557022878557436132974978561905961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269935944557022878557436132974978561905960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P04LogPositive.lo = N3.frac (549073630821) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G003082P04LogPositive.hi = N3.frac (549073631877) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G003082P04LogValue.lo = N3.frac (549073630821) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G003082P04LogValue.hi = N3.frac (549073631877) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549073630821 : Int) * 549755813888 = (549073630821 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G003082P04LogPositive.lo = q11EdgeS003G003082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (549073631877 : Int) * 549755813888 = (549073631877 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G003082P04LogPositive.hi = q11EdgeS003G003082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082P04AtanMagnitude : Rat := ((515085746531669591219 : Rat) / 67989839512500000000)
def q11EdgeS003G003082P04AtanReduced : Rat := ((67989839512500000000 : Rat) / 515085746531669591219)
def q11EdgeS003G003082P04AtanRatio : Rat := ((-243126388481669591219 : Rat) / 2128332825639178364876)
def q11EdgeS003G003082P04AtanDown : Rat := ((-125600793229 : Rat) / 1099511627776)
def q11EdgeS003G003082P04AtanUp : Rat := ((-31400198307 : Rat) / 274877906944)
def q11EdgeS003G003082P04AtanIndex : Nat := 1
theorem q11EdgeS003G003082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082P04AtanArgument = q11EdgeS003G003082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082P04AtanArgument = N3.frac (515085746531669591219) (67989839512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (0 : Int) * 67989839512500000000 ≤ (515085746531669591219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515085746531669591219 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082P04AtanMagnitude = N3.frac (515085746531669591219) (67989839512500000000) := rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (515085746531669591219 : Int) * 67989839512500000000 = (515085746531669591219 : Int) * 67989839512500000000 := rfl
  have hBridge11 : q11EdgeS003G003082P04AtanArgument = q11EdgeS003G003082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082P04AtanMagnitude = q11EdgeS003G003082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G003082P04AtanMagnitude = N3.frac (515085746531669591219) (67989839512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (1 : Int) * 67989839512500000000 < (515085746531669591219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447095907019169591218 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 67989839512500000000 * (515085746531669591219 : Int) = (67989839512500000000 : Int) * 1 * (515085746531669591219 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082P04AtanMagnitude) = N3.frac (67989839512500000000) (515085746531669591219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082P04AtanReduced = N3.frac (67989839512500000000) (515085746531669591219) := rfl
  have hInt14 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67989839512500000000 : Int) * 515085746531669591219 = (67989839512500000000 : Int) * 515085746531669591219 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082P04AtanMagnitude) = q11EdgeS003G003082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082P04AtanIndex_exact : atIdx q11EdgeS003G003082P04AtanReduced = q11EdgeS003G003082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G003082P04AtanReduced = N3.frac (67989839512500000000) (515085746531669591219) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (515085746531669591219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515085746531669591218 rfl
  have hInt12 : (1 : Int) * 515085746531669591219 ≤ (67989839512500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28832969568330408781 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G003082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (515085746531669591219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515085746531669591218 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (67989839512500000000 : Int) * 8 < (3 : Int) * 515085746531669591219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001338523495008773656 rfl
  have hBridge25 : q11EdgeS003G003082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G003082P04AtanIndex]
theorem q11EdgeS003G003082P04AtanRatio_exact : (q11EdgeS003G003082P04AtanReduced - (q11EdgeS003G003082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082P04AtanReduced * ((q11EdgeS003G003082P04AtanIndex : Rat) / 4)) = q11EdgeS003G003082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G003082P04AtanReduced = N3.frac (67989839512500000000) (515085746531669591219) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G003082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G003082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G003082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2060342986126678364876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67989839512500000000 : Int) * 4 - (1 : Int) * 515085746531669591219) * (2060342986126678364876 : Int) = (-243126388481669591219 : Int) * 515085746531669591219 * 4 := rfl
  have hBridge16 : (q11EdgeS003G003082P04AtanReduced - ((q11EdgeS003G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-243126388481669591219) (2060342986126678364876) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67989839512500000000 : Int) * (1 : Int) * (515085746531669591219 : Int) = (16997459878125000000 : Int) * 515085746531669591219 * 4 := rfl
  have hBridge22 : (q11EdgeS003G003082P04AtanReduced * ((q11EdgeS003G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (16997459878125000000) (515085746531669591219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 515085746531669591219 + (16997459878125000000 : Int) * 1) * (515085746531669591219 : Int) = (532083206409794591219 : Int) * 1 * 515085746531669591219 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082P04AtanReduced * ((q11EdgeS003G003082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (532083206409794591219) (515085746531669591219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2060342986126678364876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (515085746531669591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2128332825639178364876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (532083206409794591219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-243126388481669591219 : Int) * 515085746531669591219 * (2128332825639178364876 : Int) = (-243126388481669591219 : Int) * 2060342986126678364876 * (532083206409794591219 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P04AtanReduced - ((q11EdgeS003G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P04AtanReduced * ((q11EdgeS003G003082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-243126388481669591219) (2128332825639178364876) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082P04AtanRatio = N3.frac (-243126388481669591219) (2128332825639178364876) := rfl
  have hInt35 : (2128332825639178364876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2128332825639178364876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-243126388481669591219 : Int) * 2128332825639178364876 = (-243126388481669591219 : Int) * 2128332825639178364876 := rfl
  have hBridge38 : ((q11EdgeS003G003082P04AtanReduced - ((q11EdgeS003G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P04AtanReduced * ((q11EdgeS003G003082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082P04AtanDown_exact : rdn q11EdgeS003G003082P04AtanRatio = q11EdgeS003G003082P04AtanDown := by
  have hBridge1 : q11EdgeS003G003082P04AtanRatio = N3.frac (-243126388481669591219) (2128332825639178364876) := rfl
  have hInt2 : 0 < (2128332825639178364876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-125600793229 : Int) * 2128332825639178364876 ≤ (-243126388481669591219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 819082188837586125660 rfl
  have hInt4 : (-243126388481669591219 : Int) * 1099511627776 < ((-125600793229 : Int)+1) * 2128332825639178364876 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1309250636801592239215 rfl
  have hBridge5 : (rdn q11EdgeS003G003082P04AtanRatio) = N3.frac (-125600793229) 1099511627776 := root129_rdn_cert (-125600793229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125600793229 : Int) * 1099511627776 = (-125600793229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082P04AtanRatio) = q11EdgeS003G003082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082P04AtanUp_exact : rup q11EdgeS003G003082P04AtanRatio = q11EdgeS003G003082P04AtanUp := by
  have hBridge1 : q11EdgeS003G003082P04AtanRatio = N3.frac (-243126388481669591219) (2128332825639178364876) := rfl
  have hInt2 : 0 < (2128332825639178364876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-125600793228 : Int)-1) * 2128332825639178364876 < (-243126388481669591219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819082188837586125659 rfl
  have hInt4 : (-243126388481669591219 : Int) * 1099511627776 ≤ (-125600793228 : Int) * 2128332825639178364876 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1309250636801592239216 rfl
  have hBridge5 : (rup q11EdgeS003G003082P04AtanRatio) = N3.frac (-125600793228) 1099511627776 := root129_rup_cert (-125600793228 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P04AtanUp = N3.frac (-31400198307) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125600793228 : Int) * 274877906944 = (-31400198307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082P04AtanRatio) = q11EdgeS003G003082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082P04AtanH0 : Rat := ((8908878405838139277265227924353868381200718375108082478622918124628730622268554986460216811815316342804244581753314401221293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G003082P04AtanH1 : Rat := ((2447927271365791568323206963771337796437457871035552297133159387416103305449377314639386295138215067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G003082P04AtanH2 : Rat := ((1213126888736240670125399639074970946463232631302944679682760450262306003293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G003082P04AtanH3 : Rat := ((143235836766852493626303772036070994516261795832495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G003082P04AtanH4 : Rat := ((13156203982423134811549967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G003082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P04AtanP1 : Rat := ((15775559259754012246441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G003082P04AtanP2 : Rat := ((248868269958010558833051949162221003317166481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G003082P04AtanP3 : Rat := ((3926036140595054735917441686042980137552255379624087190157596744121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G003082P04AtanP4 : Rat := ((61935415791893220838792827985772372595722462039955447873930454226271076432195462669923361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G003082P04AtanP5 : Rat := ((977065822102515979138252738314802767316998869676070353565185596642304940005171993679561250669305768112915008201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G003082P04AtanP6 : Rat := ((15413759777258512397334154370232323491238868253839399729011378900436799732453391807328543432166691189380222072126084553737539948062641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G003082P04AtanH6_exact : hsum (-q11EdgeS003G003082P04AtanDown ^ 2) 6 0 = q11EdgeS003G003082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge8 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (-15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082P04AtanH5_exact : hsum (-q11EdgeS003G003082P04AtanDown ^ 2) 5 1 = q11EdgeS003G003082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge8 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (-15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15775559259754012246441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH6)) = q11EdgeS003G003082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P04AtanDown ^ 2) 5 0 q11EdgeS003G003082P04AtanH6 q11EdgeS003G003082P04AtanH5 q11EdgeS003G003082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cb84aeb86c133e2d : q11EdgeS003G003082P04AtanH4 = N3.frac (13156203982423134811549967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanH4_exact : hsum (-q11EdgeS003G003082P04AtanDown ^ 2) 4 2 = q11EdgeS003G003082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge8 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (-15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P04AtanH4 = N3.frac (13156203982423134811549967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb84aeb86c133e2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15775559259754012246441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15775559259754012246441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH5) = N3.frac (-15775559259754012246441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15775559259754012246441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13156203982423134811549967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH5)) = N3.frac (13156203982423134811549967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13156203982423134811549967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13156203982423134811549967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH5)) = q11EdgeS003G003082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P04AtanDown ^ 2) 4 1 q11EdgeS003G003082P04AtanH5 q11EdgeS003G003082P04AtanH4 q11EdgeS003G003082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_39b71228ed7d36cf : q11EdgeS003G003082P04AtanH3 = N3.frac (143235836766852493626303772036070994516261795832495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanH3_exact : hsum (-q11EdgeS003G003082P04AtanDown ^ 2) 3 3 = q11EdgeS003G003082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge8 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (-15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P04AtanH3 = N3.frac (143235836766852493626303772036070994516261795832495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39b71228ed7d36cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P04AtanH4 = N3.frac (13156203982423134811549967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb84aeb86c133e2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15775559259754012246441 : Int) * (13156203982423134811549967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-207546475558127896551575200405860632810789417447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH4) = N3.frac (-207546475558127896551575200405860632810789417447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-207546475558127896551575200405860632810789417447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143235836766852493626303772036070994516261795832495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH4)) = N3.frac (143235836766852493626303772036070994516261795832495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143235836766852493626303772036070994516261795832495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143235836766852493626303772036070994516261795832495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH4)) = q11EdgeS003G003082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P04AtanDown ^ 2) 3 2 q11EdgeS003G003082P04AtanH4 q11EdgeS003G003082P04AtanH3 q11EdgeS003G003082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ee199ad7115707ce : q11EdgeS003G003082P04AtanH2 = N3.frac (1213126888736240670125399639074970946463232631302944679682760450262306003293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanH2_exact : hsum (-q11EdgeS003G003082P04AtanDown ^ 2) 2 4 = q11EdgeS003G003082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge8 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (-15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P04AtanH2 = N3.frac (1213126888736240670125399639074970946463232631302944679682760450262306003293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee199ad7115707ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P04AtanH3 = N3.frac (143235836766852493626303772036070994516261795832495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39b71228ed7d36cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15775559259754012246441 : Int) * (143235836766852493626303772036070994516261795832495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2259625431035934055165105787974317001042741846371851659102529446695900295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH3) = N3.frac (-2259625431035934055165105787974317001042741846371851659102529446695900295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2259625431035934055165105787974317001042741846371851659102529446695900295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213126888736240670125399639074970946463232631302944679682760450262306003293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH3)) = N3.frac (1213126888736240670125399639074970946463232631302944679682760450262306003293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213126888736240670125399639074970946463232631302944679682760450262306003293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213126888736240670125399639074970946463232631302944679682760450262306003293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH3)) = q11EdgeS003G003082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P04AtanDown ^ 2) 2 3 q11EdgeS003G003082P04AtanH3 q11EdgeS003G003082P04AtanH2 q11EdgeS003G003082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_982ee69ff371fb73 : q11EdgeS003G003082P04AtanH1 = N3.frac (2447927271365791568323206963771337796437457871035552297133159387416103305449377314639386295138215067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanH1_exact : hsum (-q11EdgeS003G003082P04AtanDown ^ 2) 1 5 = q11EdgeS003G003082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge8 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (-15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P04AtanH1 = N3.frac (2447927271365791568323206963771337796437457871035552297133159387416103305449377314639386295138215067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_982ee69ff371fb73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P04AtanH2 = N3.frac (1213126888736240670125399639074970946463232631302944679682760450262306003293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee199ad7115707ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15775559259754012246441 : Int) * (1213126888736240670125399639074970946463232631302944679682760450262306003293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19137755122859576843043106854494895928665852286381652155673669618560477827262520637134915273530213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH2) = N3.frac (-19137755122859576843043106854494895928665852286381652155673669618560477827262520637134915273530213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19137755122859576843043106854494895928665852286381652155673669618560477827262520637134915273530213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447927271365791568323206963771337796437457871035552297133159387416103305449377314639386295138215067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH2)) = N3.frac (2447927271365791568323206963771337796437457871035552297133159387416103305449377314639386295138215067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447927271365791568323206963771337796437457871035552297133159387416103305449377314639386295138215067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447927271365791568323206963771337796437457871035552297133159387416103305449377314639386295138215067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH2)) = q11EdgeS003G003082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P04AtanDown ^ 2) 1 4 q11EdgeS003G003082P04AtanH2 q11EdgeS003G003082P04AtanH1 q11EdgeS003G003082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d18b29ef8709ef9 : q11EdgeS003G003082P04AtanH0 = N3.frac (8908878405838139277265227924353868381200718375108082478622918124628730622268554986460216811815316342804244581753314401221293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanH0_exact : hsum (-q11EdgeS003G003082P04AtanDown ^ 2) 0 6 = q11EdgeS003G003082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge8 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (-15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P04AtanH0 = N3.frac (8908878405838139277265227924353868381200718375108082478622918124628730622268554986460216811815316342804244581753314401221293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d18b29ef8709ef9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P04AtanH1 = N3.frac (2447927271365791568323206963771337796437457871035552297133159387416103305449377314639386295138215067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_982ee69ff371fb73
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15775559259754012246441 : Int) * (2447927271365791568323206963771337796437457871035552297133159387416103305449377314639386295138215067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-38617421732998985892532006636567763351712197045176993335316545784613388019799752931504337300361243121159909132255663326547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH1) = N3.frac (-38617421732998985892532006636567763351712197045176993335316545784613388019799752931504337300361243121159909132255663326547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-38617421732998985892532006636567763351712197045176993335316545784613388019799752931504337300361243121159909132255663326547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8908878405838139277265227924353868381200718375108082478622918124628730622268554986460216811815316342804244581753314401221293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH1)) = N3.frac (8908878405838139277265227924353868381200718375108082478622918124628730622268554986460216811815316342804244581753314401221293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8908878405838139277265227924353868381200718375108082478622918124628730622268554986460216811815316342804244581753314401221293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8908878405838139277265227924353868381200718375108082478622918124628730622268554986460216811815316342804244581753314401221293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P04AtanDown ^ 2)) * q11EdgeS003G003082P04AtanH1)) = q11EdgeS003G003082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P04AtanDown ^ 2) 0 5 q11EdgeS003G003082P04AtanH1 q11EdgeS003G003082P04AtanH0 q11EdgeS003G003082P04AtanH1_exact hBridge33
theorem q11EdgeS003G003082P04AtanP0_exact : (q11EdgeS003G003082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c7e1be5cfb04cdee : q11EdgeS003G003082P04AtanP1 = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanP1_exact : (q11EdgeS003G003082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G003082P04AtanP1 = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7e1be5cfb04cdee
  have hBridge2 : q11EdgeS003G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge10 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15775559259754012246441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P04AtanP0 * (q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15775559259754012246441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15775559259754012246441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P04AtanP0 * (q11EdgeS003G003082P04AtanDown ^ 2)) = q11EdgeS003G003082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04AtanDown ^ 2) 0 q11EdgeS003G003082P04AtanP0 q11EdgeS003G003082P04AtanP1 q11EdgeS003G003082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_808bbd8fc0bea4d1 : q11EdgeS003G003082P04AtanP2 = N3.frac (248868269958010558833051949162221003317166481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanP2_exact : (q11EdgeS003G003082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G003082P04AtanP2 = N3.frac (248868269958010558833051949162221003317166481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_808bbd8fc0bea4d1
  have hBridge2 : q11EdgeS003G003082P04AtanP1 = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7e1be5cfb04cdee
  have hBridge3 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge10 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15775559259754012246441 : Int) * (15775559259754012246441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (248868269958010558833051949162221003317166481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P04AtanP1 * (q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (248868269958010558833051949162221003317166481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248868269958010558833051949162221003317166481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (248868269958010558833051949162221003317166481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P04AtanP1 * (q11EdgeS003G003082P04AtanDown ^ 2)) = q11EdgeS003G003082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04AtanDown ^ 2) 1 q11EdgeS003G003082P04AtanP1 q11EdgeS003G003082P04AtanP2 q11EdgeS003G003082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9c0d91b2c4050a8c : q11EdgeS003G003082P04AtanP3 = N3.frac (3926036140595054735917441686042980137552255379624087190157596744121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanP3_exact : (q11EdgeS003G003082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G003082P04AtanP3 = N3.frac (3926036140595054735917441686042980137552255379624087190157596744121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9c0d91b2c4050a8c
  have hBridge2 : q11EdgeS003G003082P04AtanP2 = N3.frac (248868269958010558833051949162221003317166481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_808bbd8fc0bea4d1
  have hBridge3 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge10 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (248868269958010558833051949162221003317166481 : Int) * (15775559259754012246441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3926036140595054735917441686042980137552255379624087190157596744121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P04AtanP2 * (q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (3926036140595054735917441686042980137552255379624087190157596744121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3926036140595054735917441686042980137552255379624087190157596744121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3926036140595054735917441686042980137552255379624087190157596744121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P04AtanP2 * (q11EdgeS003G003082P04AtanDown ^ 2)) = q11EdgeS003G003082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04AtanDown ^ 2) 2 q11EdgeS003G003082P04AtanP2 q11EdgeS003G003082P04AtanP3 q11EdgeS003G003082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2960354f985638eb : q11EdgeS003G003082P04AtanP4 = N3.frac (61935415791893220838792827985772372595722462039955447873930454226271076432195462669923361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanP4_exact : (q11EdgeS003G003082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G003082P04AtanP4 = N3.frac (61935415791893220838792827985772372595722462039955447873930454226271076432195462669923361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2960354f985638eb
  have hBridge2 : q11EdgeS003G003082P04AtanP3 = N3.frac (3926036140595054735917441686042980137552255379624087190157596744121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9c0d91b2c4050a8c
  have hBridge3 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge10 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3926036140595054735917441686042980137552255379624087190157596744121 : Int) * (15775559259754012246441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (61935415791893220838792827985772372595722462039955447873930454226271076432195462669923361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P04AtanP3 * (q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (61935415791893220838792827985772372595722462039955447873930454226271076432195462669923361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61935415791893220838792827985772372595722462039955447873930454226271076432195462669923361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (61935415791893220838792827985772372595722462039955447873930454226271076432195462669923361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P04AtanP3 * (q11EdgeS003G003082P04AtanDown ^ 2)) = q11EdgeS003G003082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04AtanDown ^ 2) 3 q11EdgeS003G003082P04AtanP3 q11EdgeS003G003082P04AtanP4 q11EdgeS003G003082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ec820d09f72617a : q11EdgeS003G003082P04AtanP5 = N3.frac (977065822102515979138252738314802767316998869676070353565185596642304940005171993679561250669305768112915008201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanP5_exact : (q11EdgeS003G003082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G003082P04AtanP5 = N3.frac (977065822102515979138252738314802767316998869676070353565185596642304940005171993679561250669305768112915008201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ec820d09f72617a
  have hBridge2 : q11EdgeS003G003082P04AtanP4 = N3.frac (61935415791893220838792827985772372595722462039955447873930454226271076432195462669923361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2960354f985638eb
  have hBridge3 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge10 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61935415791893220838792827985772372595722462039955447873930454226271076432195462669923361 : Int) * (15775559259754012246441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (977065822102515979138252738314802767316998869676070353565185596642304940005171993679561250669305768112915008201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P04AtanP4 * (q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (977065822102515979138252738314802767316998869676070353565185596642304940005171993679561250669305768112915008201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (977065822102515979138252738314802767316998869676070353565185596642304940005171993679561250669305768112915008201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (977065822102515979138252738314802767316998869676070353565185596642304940005171993679561250669305768112915008201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P04AtanP4 * (q11EdgeS003G003082P04AtanDown ^ 2)) = q11EdgeS003G003082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04AtanDown ^ 2) 4 q11EdgeS003G003082P04AtanP4 q11EdgeS003G003082P04AtanP5 q11EdgeS003G003082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0160c6decee89e9a : q11EdgeS003G003082P04AtanP6 = N3.frac (15413759777258512397334154370232323491238868253839399729011378900436799732453391807328543432166691189380222072126084553737539948062641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanP6_exact : (q11EdgeS003G003082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G003082P04AtanP6 = N3.frac (15413759777258512397334154370232323491238868253839399729011378900436799732453391807328543432166691189380222072126084553737539948062641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0160c6decee89e9a
  have hBridge2 : q11EdgeS003G003082P04AtanP5 = N3.frac (977065822102515979138252738314802767316998869676070353565185596642304940005171993679561250669305768112915008201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ec820d09f72617a
  have hBridge3 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-125600793229 : Int) * (-125600793229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15775559259754012246441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P04AtanDown ^ 2) = (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanDown) := pow_two q11EdgeS003G003082P04AtanDown
  have hBridge10 : (q11EdgeS003G003082P04AtanDown ^ 2) = N3.frac (15775559259754012246441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (977065822102515979138252738314802767316998869676070353565185596642304940005171993679561250669305768112915008201 : Int) * (15775559259754012246441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15413759777258512397334154370232323491238868253839399729011378900436799732453391807328543432166691189380222072126084553737539948062641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P04AtanP5 * (q11EdgeS003G003082P04AtanDown ^ 2)) = N3.frac (15413759777258512397334154370232323491238868253839399729011378900436799732453391807328543432166691189380222072126084553737539948062641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15413759777258512397334154370232323491238868253839399729011378900436799732453391807328543432166691189380222072126084553737539948062641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15413759777258512397334154370232323491238868253839399729011378900436799732453391807328543432166691189380222072126084553737539948062641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P04AtanP5 * (q11EdgeS003G003082P04AtanDown ^ 2)) = q11EdgeS003G003082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P04AtanDown ^ 2) 5 q11EdgeS003G003082P04AtanP5 q11EdgeS003G003082P04AtanP6 q11EdgeS003G003082P04AtanP5_exact hBridge19
def q11EdgeS003G003082P04AtanSeries : QI := ⟨((-17585649746203104300131760245118778913612426381004832512079794437290550510106916647720836203924493492137171536125144111244264022744460659479285805810046310926821 : Rat) / (45045 * 2 ^ 520)), ((-17585649746049068792131948455117357803914238645508065654625183520516092119601928562229119819938239378440557870331208308554617814241907284120340684820756511471131 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G003082P04AtanShifted : QI := ⟨((1935109196385501045187742721154854964624944455265107778822279064690402606731883493499508416686574078134589827808679075784206333841140107427677677849335830357824205561079065899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1935109196400191015996633693349717752282639029334263301638604503177399599097831378250897841647893193827155208363596508866653244780278770777709271261614676686199773674823160533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G003082P04AtanPositive : QI := ⟨((21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G003082P04AtanValue : QI := ⟨((395702659325 : Rat) / 274877906944), ((791405318651 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4fedc28785370b06 : q11EdgeS003G003082P04AtanSeries.lo = N3.frac (-17585649746203104300131760245118778913612426381004832512079794437290550510106916647720836203924493492137171536125144111244264022744460659479285805810046310926821) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a247279bd12451f : q11EdgeS003G003082P04AtanSeries.hi = N3.frac (-17585649746049068792131948455117357803914238645508065654625183520516092119601928562229119819938239378440557870331208308554617814241907284120340684820756511471131) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanSeries_exact : atser q11EdgeS003G003082P04AtanRatio = q11EdgeS003G003082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082P04AtanRatio q11EdgeS003G003082P04AtanDown q11EdgeS003G003082P04AtanUp q11EdgeS003G003082P04AtanH0 q11EdgeS003G003082P04AtanP6 q11EdgeS003G003082P04AtanSeries
    q11EdgeS003G003082P04AtanDown_exact q11EdgeS003G003082P04AtanUp_exact q11EdgeS003G003082P04AtanH0_exact q11EdgeS003G003082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P04AtanDown = N3.frac (-125600793229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082P04AtanUp = N3.frac (-31400198307) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G003082P04AtanH0 = N3.frac (8908878405838139277265227924353868381200718375108082478622918124628730622268554986460216811815316342804244581753314401221293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d18b29ef8709ef9
  have hBridge7 : q11EdgeS003G003082P04AtanP6 = N3.frac (15413759777258512397334154370232323491238868253839399729011378900436799732453391807328543432166691189380222072126084553737539948062641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0160c6decee89e9a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-125600793229 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125600793228 rfl
  have hBridge11 : q11EdgeS003G003082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-125600793229 : Int) * (8908878405838139277265227924353868381200718375108082478622918124628730622268554986460216811815316342804244581753314401221293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1118962194553979277805893393118327075973472379378211127924194952032089647280293277763006586415325152107780405736341628393223567165025097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanH0) = N3.frac (-1118962194553979277805893393118327075973472379378211127924194952032089647280293277763006586415325152107780405736341628393223567165025097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G003082P04AtanDown) = N3.frac (125600793229) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-125600793229) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (125600793229 : Int) * (15413759777258512397334154370232323491238868253839399729011378900436799732453391807328543432166691189380222072126084553737539948062641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1935980454664923512097700213875116775515332484598454730737036833861935860978360985271994990493314567538441353143210270451359494151743171380657789 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G003082P04AtanDown) * q11EdgeS003G003082P04AtanP6) = N3.frac (1935980454664923512097700213875116775515332484598454730737036833861935860978360985271994990493314567538441353143210270451359494151743171380657789) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1935980454664923512097700213875116775515332484598454730737036833861935860978360985271994990493314567538441353143210270451359494151743171380657789 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1935980454664923512097700213875116775515332484598454730737036833861935860978360985271994990493314567538441353143210270451359494151743171380657789 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G003082P04AtanDown) * q11EdgeS003G003082P04AtanP6) / (13 : Rat)) = N3.frac (1935980454664923512097700213875116775515332484598454730737036833861935860978360985271994990493314567538441353143210270451359494151743171380657789) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1118962194553979277805893393118327075973472379378211127924194952032089647280293277763006586415325152107780405736341628393223567165025097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1935980454664923512097700213875116775515332484598454730737036833861935860978360985271994990493314567538441353143210270451359494151743171380657789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17585649746203104300131760245118778913612426381004832512079794437290550510106916647720836203924493492137171536125144111244264022744460659479285805810046310926821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanH0) - (((-q11EdgeS003G003082P04AtanDown) * q11EdgeS003G003082P04AtanP6) / (13 : Rat))) = N3.frac (-17585649746203104300131760245118778913612426381004832512079794437290550510106916647720836203924493492137171536125144111244264022744460659479285805810046310926821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1118962194553979277805893393118327075973472379378211127924194952032089647280293277763006586415325152107780405736341628393223567165025097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1935980454664923512097700213875116775515332484598454730737036833861935860978360985271994990493314567538441353143210270451359494151743171380657789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17585649746189687955580932325179941851130271821750511257961527146006542844848253432204256162296558566853052866172102712666981575570232738184814225632378352449051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanH0) + (((-q11EdgeS003G003082P04AtanDown) * q11EdgeS003G003082P04AtanP6) / (13 : Rat))) = N3.frac (-17585649746189687955580932325179941851130271821750511257961527146006542844848253432204256162296558566853052866172102712666981575570232738184814225632378352449051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-31400198307 : Int) * 1099511627776 - (-125600793229 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G003082P04AtanUp - q11EdgeS003G003082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17585649746189687955580932325179941851130271821750511257961527146006542844848253432204256162296558566853052866172102712666981575570232738184814225632378352449051 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17585649746049068792131948455117357803914238645508065654625183520516092119601928562229119819938239378440557870331208308554617814241907284120340684820756511471131 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanH0) + (((-q11EdgeS003G003082P04AtanDown) * q11EdgeS003G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P04AtanUp - q11EdgeS003G003082P04AtanDown)) = N3.frac (-17585649746049068792131948455117357803914238645508065654625183520516092119601928562229119819938239378440557870331208308554617814241907284120340684820756511471131) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G003082P04AtanSeries.lo = N3.frac (-17585649746203104300131760245118778913612426381004832512079794437290550510106916647720836203924493492137171536125144111244264022744460659479285805810046310926821) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fedc28785370b06
  have hBridge53 : q11EdgeS003G003082P04AtanSeries.hi = N3.frac (-17585649746049068792131948455117357803914238645508065654625183520516092119601928562229119819938239378440557870331208308554617814241907284120340684820756511471131) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a247279bd12451f
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17585649746203104300131760245118778913612426381004832512079794437290550510106916647720836203924493492137171536125144111244264022744460659479285805810046310926821 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17585649746203104300131760245118778913612426381004832512079794437290550510106916647720836203924493492137171536125144111244264022744460659479285805810046310926821 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanH0) - (((-q11EdgeS003G003082P04AtanDown) * q11EdgeS003G003082P04AtanP6) / (13 : Rat))) = q11EdgeS003G003082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17585649746049068792131948455117357803914238645508065654625183520516092119601928562229119819938239378440557870331208308554617814241907284120340684820756511471131 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17585649746049068792131948455117357803914238645508065654625183520516092119601928562229119819938239378440557870331208308554617814241907284120340684820756511471131 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G003082P04AtanDown * q11EdgeS003G003082P04AtanH0) + (((-q11EdgeS003G003082P04AtanDown) * q11EdgeS003G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P04AtanUp - q11EdgeS003G003082P04AtanDown)) = q11EdgeS003G003082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8cf3b7330c9bf927 : q11EdgeS003G003082P04AtanShifted.lo = N3.frac (1935109196385501045187742721154854964624944455265107778822279064690402606731883493499508416686574078134589827808679075784206333841140107427677677849335830357824205561079065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0669160620be573f : q11EdgeS003G003082P04AtanShifted.hi = N3.frac (1935109196400191015996633693349717752282639029334263301638604503177399599097831378250897841647893193827155208363596508866653244780278770777709271261614676686199773674823160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanShifted_exact : atanS q11EdgeS003G003082P04AtanReduced = q11EdgeS003G003082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082P04AtanReduced q11EdgeS003G003082P04AtanRatio q11EdgeS003G003082P04AtanIndex q11EdgeS003G003082P04AtanSeries q11EdgeS003G003082P04AtanShifted
    q11EdgeS003G003082P04AtanIndex_exact q11EdgeS003G003082P04AtanRatio_exact q11EdgeS003G003082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G003082P04AtanSeries.lo = N3.frac (-17585649746203104300131760245118778913612426381004832512079794437290550510106916647720836203924493492137171536125144111244264022744460659479285805810046310926821) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fedc28785370b06
  have hBridge9 : q11EdgeS003G003082P04AtanSeries.hi = N3.frac (-17585649746049068792131948455117357803914238645508065654625183520516092119601928562229119819938239378440557870331208308554617814241907284120340684820756511471131) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a247279bd12451f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17585649746203104300131760245118778913612426381004832512079794437290550510106916647720836203924493492137171536125144111244264022744460659479285805810046310926821 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1935109196385501045187742721154854964624944455265107778822279064690402606731883493499508416686574078134589827808679075784206333841140107427677677849335830357824205561079065899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G003082P04AtanSeries.lo) = N3.frac (1935109196385501045187742721154854964624944455265107778822279064690402606731883493499508416686574078134589827808679075784206333841140107427677677849335830357824205561079065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17585649746049068792131948455117357803914238645508065654625183520516092119601928562229119819938239378440557870331208308554617814241907284120340684820756511471131 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1935109196400191015996633693349717752282639029334263301638604503177399599097831378250897841647893193827155208363596508866653244780278770777709271261614676686199773674823160533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G003082P04AtanSeries.hi) = N3.frac (1935109196400191015996633693349717752282639029334263301638604503177399599097831378250897841647893193827155208363596508866653244780278770777709271261614676686199773674823160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G003082P04AtanShifted.lo = N3.frac (1935109196385501045187742721154854964624944455265107778822279064690402606731883493499508416686574078134589827808679075784206333841140107427677677849335830357824205561079065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cf3b7330c9bf927
  have hBridge21 : q11EdgeS003G003082P04AtanShifted.hi = N3.frac (1935109196400191015996633693349717752282639029334263301638604503177399599097831378250897841647893193827155208363596508866653244780278770777709271261614676686199773674823160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0669160620be573f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1935109196385501045187742721154854964624944455265107778822279064690402606731883493499508416686574078134589827808679075784206333841140107427677677849335830357824205561079065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1935109196385501045187742721154854964624944455265107778822279064690402606731883493499508416686574078134589827808679075784206333841140107427677677849335830357824205561079065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G003082P04AtanSeries.lo) = q11EdgeS003G003082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1935109196400191015996633693349717752282639029334263301638604503177399599097831378250897841647893193827155208363596508866653244780278770777709271261614676686199773674823160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1935109196400191015996633693349717752282639029334263301638604503177399599097831378250897841647893193827155208363596508866653244780278770777709271261614676686199773674823160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G003082P04AtanSeries.hi) = q11EdgeS003G003082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G003082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a80d18f6b3e2668e : q11EdgeS003G003082P04AtanPositive.lo = N3.frac (21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0720824e5e9c275c : q11EdgeS003G003082P04AtanPositive.hi = N3.frac (21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P04AtanPositive_exact : atanP q11EdgeS003G003082P04AtanMagnitude = q11EdgeS003G003082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082P04AtanMagnitude q11EdgeS003G003082P04AtanReduced q11EdgeS003G003082P04AtanShifted q11EdgeS003G003082P04AtanPositive
    q11EdgeS003G003082P04AtanReduced_exact q11EdgeS003G003082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P04AtanMagnitude = N3.frac (515085746531669591219) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (1 : Int) * 67989839512500000000 < (515085746531669591219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447095907019169591218 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082P04AtanShifted.lo = N3.frac (1935109196385501045187742721154854964624944455265107778822279064690402606731883493499508416686574078134589827808679075784206333841140107427677677849335830357824205561079065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cf3b7330c9bf927
  have hBridge24 : q11EdgeS003G003082P04AtanShifted.hi = N3.frac (1935109196400191015996633693349717752282639029334263301638604503177399599097831378250897841647893193827155208363596508866653244780278770777709271261614676686199773674823160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0669160620be573f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1935109196400191015996633693349717752282639029334263301638604503177399599097831378250897841647893193827155208363596508866653244780278770777709271261614676686199773674823160533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P04AtanShifted.hi) = N3.frac (21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1935109196385501045187742721154854964624944455265107778822279064690402606731883493499508416686574078134589827808679075784206333841140107427677677849335830357824205561079065899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P04AtanShifted.lo) = N3.frac (21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082P04AtanPositive.lo = N3.frac (21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a80d18f6b3e2668e
  have hBridge46 : q11EdgeS003G003082P04AtanPositive.hi = N3.frac (21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0720824e5e9c275c
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P04AtanShifted.hi) = q11EdgeS003G003082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P04AtanShifted.lo) = q11EdgeS003G003082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082P04AtanValue_exact : atanI q11EdgeS003G003082P04AtanArgument = q11EdgeS003G003082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082P04AtanArgument q11EdgeS003G003082P04AtanMagnitude q11EdgeS003G003082P04AtanPositive q11EdgeS003G003082P04AtanValue
    q11EdgeS003G003082P04AtanMagnitude_exact q11EdgeS003G003082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P04AtanArgument = N3.frac (515085746531669591219) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (0 : Int) * 67989839512500000000 ≤ (515085746531669591219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515085746531669591219 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P04AtanPositive.lo = N3.frac (21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a80d18f6b3e2668e
  have hBridge10 : q11EdgeS003G003082P04AtanPositive.hi = N3.frac (21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0720824e5e9c275c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1582810637300 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10239127517391449659736760181967517636543995079771172436500336055944389117807352308383467032594006380941825216872519377673946108809111402182847609113389891272957197164899991552 rfl
  have hInt13 : (21226263782060305913976334934515680704646793784597663256249177823495217555086870274357708106051994157659521617634256585543575970679453324629394500717000267457285146057322851627 : Int) * 1099511627776 < ((1582810637300 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4505860475876721393737652807392402744615869016629812907727149911644645568097504224088223098288028894944343851780074962187073023301829350825870743412954300727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G003082P04AtanPositive.lo) = N3.frac (1582810637300) 1099511627776 := root129_rdn_cert (1582810637300 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1582810637302 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11645933321250343607626398740568683513090341001962680507631805669864372575406821021343232080437873342517726622107956265402959072398247720723738140507183040413317128443444330495 rfl
  have hInt17 : (21226263782074995884858950846676884347571860423613618380971302582464219474173955588947042704442837556014445448843584195005453726961854959678731189789833817550704305933698667221 : Int) * 1099511627776 ≤ (1582810637302 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3099054672017827445848014248791236868069523094438304836595680297724662110498035511128458050444161933368442446544638074458060059712693032284980212019161151586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G003082P04AtanPositive.hi) = N3.frac (1582810637302) 1099511627776 := root129_rup_cert (1582810637302 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082P04AtanValue.lo = N3.frac (395702659325) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G003082P04AtanValue.hi = N3.frac (791405318651) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1582810637300 : Int) * 274877906944 = (395702659325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082P04AtanPositive.lo) = q11EdgeS003G003082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1582810637302 : Int) * 549755813888 = (791405318651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082P04AtanPositive.hi) = q11EdgeS003G003082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082P04 : EV := ⟨⟨((-557869142767 : Rat) / 1099511627776), ((-34866821315 : Rat) / 68719476736)⟩, ⟨((549073630821 : Rat) / 1099511627776), ((549073631877 : Rat) / 1099511627776)⟩, ⟨((395702659325 : Rat) / 274877906944), ((791405318651 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G003082P04AtU_exact : edge q11EdgeS003G003082P04U q11EdgeS003G003082Y = q11EdgeS003G003082P04 := by
  refine q11Edge082_exact q11EdgeS003G003082P04U q11EdgeS003G003082Y q11EdgeS003G003082P04LogArgument q11EdgeS003G003082P04AtanArgument q11EdgeS003G003082P04LogValue q11EdgeS003G003082P04AtanValue q11EdgeS003G003082P04
    q11EdgeS003G003082P04LogArgument_exact q11EdgeS003G003082P04AtanArgument_exact q11EdgeS003G003082P04LogValue_exact q11EdgeS003G003082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P04U = N3.frac (515085746531669591219) (315320765905721405000) := rfl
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
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (515085746531669591219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515085746531669591219 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082P04LogValue.lo = N3.frac (549073630821) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G003082P04LogValue.hi = N3.frac (549073631877) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (549073630821 : Int) * (1099511627776 : Int) = (549073630821 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.lo) = N3.frac (549073630821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (549073631877 : Int) * (1099511627776 : Int) = (549073631877 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.hi) = N3.frac (549073631877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082P04AtanValue.lo = N3.frac (395702659325) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G003082P04AtanValue.hi = N3.frac (791405318651) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((549073630821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-550437996955 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.lo) - (1 : Rat)) = N3.frac (-550437996955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (515085746531669591219 : Int) * (-550437996955 : Int) * (69339769718514956992623149056000 : Int) = (-56704553316192609652494003347629 : Int) * 315320765905721405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.lo) - (1 : Rat))) = N3.frac (-56704553316192609652494003347629) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (395702659325 : Int) * (541716950925898101504868352 : Int) = (168148501888601322369140625 : Int) * 63064153181144281 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082P04AtanValue.lo) = N3.frac (168148501888601322369140625) (541716950925898101504868352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-56704553316192609652494003347629 : Int) * 541716950925898101504868352 + (168148501888601322369140625 : Int) * 69339769718514956992623149056000) * (69339769718514956992623149056000 : Int) = (-35181545074451640389244003347629 : Int) * 69339769718514956992623149056000 * 541716950925898101504868352 := rfl
  have hBridge57 : ((q11EdgeS003G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P04AtanValue.lo)) = N3.frac (-35181545074451640389244003347629) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((549073631877 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-550437995899 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.hi) - (1 : Rat)) = N3.frac (-550437995899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (515085746531669591219 : Int) * (-550437995899 : Int) * (346698848592574784963115745280000 : Int) = (-283522766037032499925026928410881 : Int) * 315320765905721405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.hi) - (1 : Rat))) = N3.frac (-283522766037032499925026928410881) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (791405318651 : Int) * (1083433901851796203009736704 : Int) = (336297003777627581235234375 : Int) * 63064153181144281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082P04AtanValue.hi) = N3.frac (336297003777627581235234375) (1083433901851796203009736704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-283522766037032499925026928410881 : Int) * 1083433901851796203009736704 + (336297003777627581235234375 : Int) * 346698848592574784963115745280000) * (346698848592574784963115745280000 : Int) = (-175907724828191673929751928410881 : Int) * 346698848592574784963115745280000 * 1083433901851796203009736704 := rfl
  have hBridge77 : ((q11EdgeS003G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P04AtanValue.hi)) = N3.frac (-175907724828191673929751928410881) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69339769718514956992623149056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-557869142767 : Int) * 69339769718514956992623149056000 ≤ (-35181545074451640389244003347629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44085710771488143752430297808896 rfl
  have hInt80 : (-35181545074451640389244003347629 : Int) * 1099511627776 < ((-557869142767 : Int)+1) * 69339769718514956992623149056000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25254058947026813240192851247103 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P04AtanValue.lo))) = N3.frac (-557869142767) 1099511627776 := root129_rdn_cert (-557869142767 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346698848592574784963115745280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-557869141040 : Int)-1) * 346698848592574784963115745280000 < (-175907724828191673929751928410881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25689720896898203493360776249343 rfl
  have hInt84 : (-175907724828191673929751928410881 : Int) * 1099511627776 ≤ (-557869141040 : Int) * 346698848592574784963115745280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321009127695676581469754969030656 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P04AtanValue.hi))) = N3.frac (-557869141040) 1099511627776 := root129_rup_cert (-557869141040 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082P04.g.lo = N3.frac (-557869142767) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-557869142767 : Int) * 1099511627776 = (-557869142767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P04AtanValue.lo))) = q11EdgeS003G003082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082P04.g.hi = N3.frac (-34866821315) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-557869141040 : Int) * 68719476736 = (-34866821315 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P04AtanValue.hi))) = q11EdgeS003G003082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082P04.l.lo = N3.frac (549073630821) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (549073630821 : Int) * 1099511627776 = (549073630821 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.lo) = q11EdgeS003G003082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082P04.l.hi = N3.frac (549073631877) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (549073631877 : Int) * 1099511627776 = (549073631877 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P04LogValue.hi) = q11EdgeS003G003082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082P04.a.lo = N3.frac (395702659325) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (395702659325 : Int) * 274877906944 = (395702659325 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G003082P04AtanValue.lo = q11EdgeS003G003082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082P04.a.hi = N3.frac (791405318651) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791405318651 : Int) * 549755813888 = (791405318651 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G003082P04AtanValue.hi = q11EdgeS003G003082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082P04_exact : edge (q11EdgeS003G003082X - pinnedEdge 4) q11EdgeS003G003082Y = q11EdgeS003G003082P04 := by
  rw [q11EdgeS003G003082P04U_exact]
  exact q11EdgeS003G003082P04AtU_exact

end Li2Lean.P0.Q11Data
end
