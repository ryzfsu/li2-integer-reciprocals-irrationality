/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G011.Coordinates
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
def q11EdgeS003G011082E2U : Rat := ((7435377872962492361 : Rat) / 19764773452254445000)
def q11EdgeS003G011082E2LogArgument : Rat := ((79203210050606155638088888128983354321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082E2AtanArgument : Rat := ((7435377872962492361 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082E2U_exact : q11EdgeS003G011082X - 2 = q11EdgeS003G011082E2U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 1 - (2 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (7435377872962492361 : Int) * 19764773452254445000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082X - (2 : Rat)) = N3.frac (7435377872962492361) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082E2U = N3.frac (7435377872962492361) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7435377872962492361 : Int) * 19764773452254445000 = (7435377872962492361 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X - (2 : Rat)) = q11EdgeS003G011082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082E2LogArgument_exact : q11EdgeS003G011082E2U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082E2LogArgument := by
  have hBridge1 : q11EdgeS003G011082E2U = N3.frac (7435377872962492361) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7435377872962492361 : Int) * (7435377872962492361 : Int) * (390646269618942091866053022258025000000 : Int) = (55284844113740237190823263128983354321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082E2U * q11EdgeS003G011082E2U) = N3.frac (55284844113740237190823263128983354321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2U ^ 2) = (q11EdgeS003G011082E2U * q11EdgeS003G011082E2U) := pow_two q11EdgeS003G011082E2U
  have hBridge8 : (q11EdgeS003G011082E2U ^ 2) = N3.frac (55284844113740237190823263128983354321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((55284844113740237190823263128983354321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (79203210050606155638088888128983354321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082E2U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (79203210050606155638088888128983354321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082E2LogArgument = N3.frac (79203210050606155638088888128983354321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79203210050606155638088888128983354321 : Int) * 390646269618942091866053022258025000000 = (79203210050606155638088888128983354321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082E2U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082E2AtanArgument_exact : q11EdgeS003G011082E2U / q11EdgeS003G011082Y = q11EdgeS003G011082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G011082E2U = N3.frac (7435377872962492361) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7435377872962492361 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (7435377872962492361 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082E2U / q11EdgeS003G011082Y) = N3.frac (7435377872962492361) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082E2AtanArgument = N3.frac (7435377872962492361) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7435377872962492361 : Int) * 4890640646875000000 = (7435377872962492361 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082E2U / q11EdgeS003G011082Y) = q11EdgeS003G011082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082E2LogK : Int := -2
def q11EdgeS003G011082E2LogDown : Rat := ((891700314893 : Rat) / 1099511627776)
def q11EdgeS003G011082E2LogUp : Rat := ((445850157447 : Rat) / 549755813888)
def q11EdgeS003G011082E2LogY : Rat := ((-207811312883 : Rat) / 1991211942669)
theorem q11EdgeS003G011082E2LogK_exact : logRed q11EdgeS003G011082E2LogArgument = q11EdgeS003G011082E2LogK := by
  have hBridge1 : q11EdgeS003G011082E2LogArgument = N3.frac (79203210050606155638088888128983354321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (183622471618296035778656049051362300081 : Int) * 79203210050606155638088888128983354321 + (-37229305181339346450157945326236832846 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082E2LogArgument.num = (79203210050606155638088888128983354321 : Int) ∧ q11EdgeS003G011082E2LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (183622471618296035778656049051362300081) (-37229305181339346450157945326236832846) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 79203210050606155638088888128983354321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79203210050606155638088888128983354321 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79203210050606155638088888128983354321 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48830783702367761483256627782253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79203210050606155638088888128983354321 : Int) * 8 * (48830783702367761483256627782253125000 : Int) = (79203210050606155638088888128983354321 : Int) * 390646269618942091866053022258025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G011082E2LogArgument / pow2z (-3 : Int)) = N3.frac (79203210050606155638088888128983354321) (48830783702367761483256627782253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (48830783702367761483256627782253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48830783702367761483256627782253124999 rfl
  have hInt42 : (4 : Int) * 48830783702367761483256627782253125000 < (79203210050606155638088888128983354321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42286495342347420981240153257937562962 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G011082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (125 : Int) - 128 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G011082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79203210050606155638088888128983354321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G011082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G011082E2LogDown_exact : rdn (q11EdgeS003G011082E2LogArgument / pow2z q11EdgeS003G011082E2LogK) = q11EdgeS003G011082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G011082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G011082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G011082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G011082E2LogArgument = N3.frac (79203210050606155638088888128983354321) (390646269618942091866053022258025000000) := rfl
  have hInt11 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79203210050606155638088888128983354321 : Int) * 4 * (97661567404735522966513255564506250000 : Int) = (79203210050606155638088888128983354321 : Int) * 390646269618942091866053022258025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082E2LogArgument / pow2z q11EdgeS003G011082E2LogK) = N3.frac (79203210050606155638088888128983354321) (97661567404735522966513255564506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (97661567404735522966513255564506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (891700314893 : Int) * 97661567404735522966513255564506250000 ≤ (79203210050606155638088888128983354321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79806912497809851347643354424691970096 rfl
  have hInt19 : (79203210050606155638088888128983354321 : Int) * 1099511627776 < ((891700314893 : Int)+1) * 97661567404735522966513255564506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17854654906925671618869901139814279903 rfl
  have hBridge20 : (rdn (q11EdgeS003G011082E2LogArgument / pow2z q11EdgeS003G011082E2LogK)) = N3.frac (891700314893) 1099511627776 := root129_rdn_cert (891700314893 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G011082E2LogDown = N3.frac (891700314893) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (891700314893 : Int) * 1099511627776 = (891700314893 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G011082E2LogArgument / pow2z q11EdgeS003G011082E2LogK)) = q11EdgeS003G011082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G011082E2LogUp_exact : rup (q11EdgeS003G011082E2LogArgument / pow2z q11EdgeS003G011082E2LogK) = q11EdgeS003G011082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G011082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G011082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G011082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G011082E2LogArgument = N3.frac (79203210050606155638088888128983354321) (390646269618942091866053022258025000000) := rfl
  have hInt18 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79203210050606155638088888128983354321 : Int) * 4 * (97661567404735522966513255564506250000 : Int) = (79203210050606155638088888128983354321 : Int) * 390646269618942091866053022258025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G011082E2LogArgument / pow2z q11EdgeS003G011082E2LogK) = N3.frac (79203210050606155638088888128983354321) (97661567404735522966513255564506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (97661567404735522966513255564506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((891700314894 : Int)-1) * 97661567404735522966513255564506250000 < (79203210050606155638088888128983354321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79806912497809851347643354424691970095 rfl
  have hInt26 : (79203210050606155638088888128983354321 : Int) * 1099511627776 ≤ (891700314894 : Int) * 97661567404735522966513255564506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17854654906925671618869901139814279904 rfl
  have hBridge27 : (rup (q11EdgeS003G011082E2LogArgument / pow2z q11EdgeS003G011082E2LogK)) = N3.frac (891700314894) 1099511627776 := root129_rup_cert (891700314894 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G011082E2LogUp = N3.frac (445850157447) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (891700314894 : Int) * 549755813888 = (445850157447 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G011082E2LogArgument / pow2z q11EdgeS003G011082E2LogK)) = q11EdgeS003G011082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G011082E2LogY_exact : logCoordinate q11EdgeS003G011082E2LogDown = q11EdgeS003G011082E2LogY := by
  have hBridge1 : q11EdgeS003G011082E2LogDown = N3.frac (891700314893) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((891700314893 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-207811312883 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082E2LogDown - (1 : Rat)) = N3.frac (-207811312883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((891700314893 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1991211942669 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082E2LogDown + (1 : Rat)) = N3.frac (1991211942669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-207811312883 : Int) * 1099511627776 * (1991211942669 : Int) = (-207811312883 : Int) * 1099511627776 * (1991211942669 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082E2LogDown - (1 : Rat)) / (q11EdgeS003G011082E2LogDown + (1 : Rat))) = N3.frac (-207811312883) (1991211942669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082E2LogDown = ((q11EdgeS003G011082E2LogDown - (1 : Rat)) / (q11EdgeS003G011082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082E2LogDown = N3.frac (-207811312883) (1991211942669) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt23 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-207811312883 : Int) * 1991211942669 = (-207811312883 : Int) * 1991211942669 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082E2LogDown = q11EdgeS003G011082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082E2LogH0 : Rat := ((14023489843113669057879564393336616761871635897613854411301488207598277811314670010506050608171231815834870438270197735035396 : Rat) / 13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755)
def q11EdgeS003G011082E2LogH1 : Rat := ((1182406155176230227721691495640703728044769246814842040395160569178638107414056357160266249832281969 : Rat) / 3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955)
def q11EdgeS003G011082E2LogH2 : Rat := ((179153892353967195481375561299865995107456593299891876247866493826280026656 : Rat) / 888795599228363787923663370648856746135322592310496654275395068095696388155)
def q11EdgeS003G011082E2LogH3 : Rat := ((6459441986283889004730380902849946794424521974245 : Rat) / 44832908520976626446983368583825335139532887976871)
def q11EdgeS003G011082E2LogH4 : Rat := ((543244998552636882311412 : Rat) / 4846019445211575819031019)
def q11EdgeS003G011082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082E2LogP1 : Rat := ((43185541762156121771689 : Rat) / 3964925000627652942843561)
def q11EdgeS003G011082E2LogP2 : Rat := ((1864991017290930471226489851559631312241912721 : Rat) / 15720630260602193689201960412510182451524519160721)
def q11EdgeS003G011082E2LogP3 : Rat := ((80540647463263507670793447343516834100560051919803401770564626755769 : Rat) / 62331119945885252659581587032517226352347298681515349780352381398918967481)
def q11EdgeS003G011082E2LogP4 : Rat := ((3478191494575859719902601630288819113759403608499333808085240963910194352943961668581623841 : Rat) / 247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841)
def q11EdgeS003G011082E2LogP5 : Rat := ((150207584045782007829314219330368607419961623559869243246886602635471315978616161935728853959913815603765481237449 : Rat) / 979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801)
def q11EdgeS003G011082E2LogP6 : Rat := ((6486795893801694493203412044261853375620272844873888431432313524009329413984354078729695072634152470106920722711689147995590225974781361 : Rat) / 3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361)
theorem q11EdgeS003G011082E2LogH6_exact : hsum (q11EdgeS003G011082E2LogY ^ 2) 6 0 = q11EdgeS003G011082E2LogH6 := by
  have hBridge1 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt2 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge6 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge8 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082E2LogH5_exact : hsum (q11EdgeS003G011082E2LogY ^ 2) 5 1 = q11EdgeS003G011082E2LogH5 := by
  have hBridge1 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt2 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge6 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge8 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43185541762156121771689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3964925000627652942843561 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH6)) = q11EdgeS003G011082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 5 0 q11EdgeS003G011082E2LogH6 q11EdgeS003G011082E2LogH5 q11EdgeS003G011082E2LogH6_exact hBridge32
theorem q11EdgeS003G011082E2LogH4_exact : hsum (q11EdgeS003G011082E2LogY ^ 2) 4 2 = q11EdgeS003G011082E2LogH4 := by
  have hBridge1 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt2 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge6 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge8 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E2LogH4 = N3.frac (543244998552636882311412) (4846019445211575819031019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43614175006904182371279171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43185541762156121771689 : Int) * (1 : Int) * (43614175006904182371279171 : Int) = (43185541762156121771689 : Int) * 3964925000627652942843561 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH5) = N3.frac (43185541762156121771689) (43614175006904182371279171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43614175006904182371279171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4846019445211575819031019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43614175006904182371279171 + (43185541762156121771689 : Int) * 9) * (4846019445211575819031019 : Int) = (543244998552636882311412 : Int) * 9 * 43614175006904182371279171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH5)) = N3.frac (543244998552636882311412) (4846019445211575819031019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4846019445211575819031019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4846019445211575819031019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (543244998552636882311412 : Int) * 4846019445211575819031019 = (543244998552636882311412 : Int) * 4846019445211575819031019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH5)) = q11EdgeS003G011082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 4 1 q11EdgeS003G011082E2LogH5 q11EdgeS003G011082E2LogH4 q11EdgeS003G011082E2LogH5_exact hBridge32
theorem q11EdgeS003G011082E2LogH3_exact : hsum (q11EdgeS003G011082E2LogY ^ 2) 3 3 = q11EdgeS003G011082E2LogH3 := by
  have hBridge1 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt2 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge6 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge8 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E2LogH3 = N3.frac (6459441986283889004730380902849946794424521974245) (44832908520976626446983368583825335139532887976871) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E2LogH4 = N3.frac (543244998552636882311412) (4846019445211575819031019) := rfl
  have hInt19 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4846019445211575819031019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6404701217282375206711909797689333591361841139553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43185541762156121771689 : Int) * (543244998552636882311412 : Int) * (6404701217282375206711909797689333591361841139553 : Int) = (7820109857359114002638729308659029008954404956 : Int) * 3964925000627652942843561 * 4846019445211575819031019 := rfl
  have hBridge23 : ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH4) = N3.frac (7820109857359114002638729308659029008954404956) (6404701217282375206711909797689333591361841139553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6404701217282375206711909797689333591361841139553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44832908520976626446983368583825335139532887976871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6404701217282375206711909797689333591361841139553 + (7820109857359114002638729308659029008954404956 : Int) * 7) * (44832908520976626446983368583825335139532887976871 : Int) = (6459441986283889004730380902849946794424521974245 : Int) * 7 * 6404701217282375206711909797689333591361841139553 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH4)) = N3.frac (6459441986283889004730380902849946794424521974245) (44832908520976626446983368583825335139532887976871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44832908520976626446983368583825335139532887976871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44832908520976626446983368583825335139532887976871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6459441986283889004730380902849946794424521974245 : Int) * 44832908520976626446983368583825335139532887976871 = (6459441986283889004730380902849946794424521974245 : Int) * 44832908520976626446983368583825335139532887976871 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH4)) = q11EdgeS003G011082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 3 2 q11EdgeS003G011082E2LogH4 q11EdgeS003G011082E2LogH3 q11EdgeS003G011082E2LogH4_exact hBridge32
theorem q11EdgeS003G011082E2LogH2_exact : hsum (q11EdgeS003G011082E2LogY ^ 2) 2 4 = q11EdgeS003G011082E2LogH2 := by
  have hBridge1 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt2 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge6 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge8 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E2LogH2 = N3.frac (179153892353967195481375561299865995107456593299891876247866493826280026656) (888795599228363787923663370648856746135322592310496654275395068095696388155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E2LogH3 = N3.frac (6459441986283889004730380902849946794424521974245) (44832908520976626446983368583825335139532887976871) := rfl
  have hInt19 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44832908520976626446983368583825335139532887976871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177759119845672757584732674129771349227064518462099330855079013619139277631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43185541762156121771689 : Int) * (6459441986283889004730380902849946794424521974245 : Int) * (177759119845672757584732674129771349227064518462099330855079013619139277631 : Int) = (278954501658887579328577434018929176078414967558509078557496041428149805 : Int) * 3964925000627652942843561 * 44832908520976626446983368583825335139532887976871 := rfl
  have hBridge23 : ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH3) = N3.frac (278954501658887579328577434018929176078414967558509078557496041428149805) (177759119845672757584732674129771349227064518462099330855079013619139277631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177759119845672757584732674129771349227064518462099330855079013619139277631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (888795599228363787923663370648856746135322592310496654275395068095696388155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177759119845672757584732674129771349227064518462099330855079013619139277631 + (278954501658887579328577434018929176078414967558509078557496041428149805 : Int) * 5) * (888795599228363787923663370648856746135322592310496654275395068095696388155 : Int) = (179153892353967195481375561299865995107456593299891876247866493826280026656 : Int) * 5 * 177759119845672757584732674129771349227064518462099330855079013619139277631 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH3)) = N3.frac (179153892353967195481375561299865995107456593299891876247866493826280026656) (888795599228363787923663370648856746135322592310496654275395068095696388155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (888795599228363787923663370648856746135322592310496654275395068095696388155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (888795599228363787923663370648856746135322592310496654275395068095696388155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179153892353967195481375561299865995107456593299891876247866493826280026656 : Int) * 888795599228363787923663370648856746135322592310496654275395068095696388155 = (179153892353967195481375561299865995107456593299891876247866493826280026656 : Int) * 888795599228363787923663370648856746135322592310496654275395068095696388155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH3)) = q11EdgeS003G011082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 2 3 q11EdgeS003G011082E2LogH3 q11EdgeS003G011082E2LogH2 q11EdgeS003G011082E2LogH3_exact hBridge32
theorem q11EdgeS003G011082E2LogH1_exact : hsum (q11EdgeS003G011082E2LogY ^ 2) 1 5 = q11EdgeS003G011082E2LogH1 := by
  have hBridge1 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt2 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge6 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge8 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E2LogH1 = N3.frac (1182406155176230227721691495640703728044769246814842040395160569178638107414056357160266249832281969) (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E2LogH2 = N3.frac (179153892353967195481375561299865995107456593299891876247866493826280026656) (888795599228363787923663370648856746135322592310496654275395068095696388155) := rfl
  have hInt19 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (888795599228363787923663370648856746135322592310496654275395068095696388155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43185541762156121771689 : Int) * (179153892353967195481375561299865995107456593299891876247866493826280026656 : Int) * (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 : Int) = (7736857900105072629918243744987892884549676290509191141067417779147286518981660626221768866141984 : Int) * 3964925000627652942843561 * 888795599228363787923663370648856746135322592310496654275395068095696388155 := rfl
  have hBridge23 : ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH2) = N3.frac (7736857900105072629918243744987892884549676290509191141067417779147286518981660626221768866141984) (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 + (7736857900105072629918243744987892884549676290509191141067417779147286518981660626221768866141984 : Int) * 3) * (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 : Int) = (1182406155176230227721691495640703728044769246814842040395160569178638107414056357160266249832281969 : Int) * 3 * 3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH2)) = N3.frac (1182406155176230227721691495640703728044769246814842040395160569178638107414056357160266249832281969) (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1182406155176230227721691495640703728044769246814842040395160569178638107414056357160266249832281969 : Int) * 3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 = (1182406155176230227721691495640703728044769246814842040395160569178638107414056357160266249832281969 : Int) * 3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH2)) = q11EdgeS003G011082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 1 4 q11EdgeS003G011082E2LogH2 q11EdgeS003G011082E2LogH1 q11EdgeS003G011082E2LogH2_exact hBridge32
theorem q11EdgeS003G011082E2LogH0_exact : hsum (q11EdgeS003G011082E2LogY ^ 2) 0 6 = q11EdgeS003G011082E2LogH0 := by
  have hBridge1 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt2 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge6 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge8 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E2LogH0 = N3.frac (14023489843113669057879564393336616761871635897613854411301488207598277811314670010506050608171231815834870438270197735035396) (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E2LogH1 = N3.frac (1182406155176230227721691495640703728044769246814842040395160569178638107414056357160266249832281969) (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955) := rfl
  have hInt19 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43185541762156121771689 : Int) * (1182406155176230227721691495640703728044769246814842040395160569178638107414056357160266249832281969 : Int) * (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 : Int) = (51062850394193542312803969919443918192861783800180743027640413002446938199736175266827918223953092595847857138106089375641 : Int) * 3964925000627652942843561 * 3524007891828375465275319755687147505480658711572998547762279454198472462685224089602133442898419955 := rfl
  have hBridge23 : ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH1) = N3.frac (51062850394193542312803969919443918192861783800180743027640413002446938199736175266827918223953092595847857138106089375641) (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 + (51062850394193542312803969919443918192861783800180743027640413002446938199736175266827918223953092595847857138106089375641 : Int) * 1) * (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 : Int) = (14023489843113669057879564393336616761871635897613854411301488207598277811314670010506050608171231815834870438270197735035396 : Int) * 1 * 13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH1)) = N3.frac (14023489843113669057879564393336616761871635897613854411301488207598277811314670010506050608171231815834870438270197735035396) (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14023489843113669057879564393336616761871635897613854411301488207598277811314670010506050608171231815834870438270197735035396 : Int) * 13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 = (14023489843113669057879564393336616761871635897613854411301488207598277811314670010506050608171231815834870438270197735035396 : Int) * 13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082E2LogY ^ 2) * q11EdgeS003G011082E2LogH1)) = q11EdgeS003G011082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 0 5 q11EdgeS003G011082E2LogH1 q11EdgeS003G011082E2LogH0 q11EdgeS003G011082E2LogH1_exact hBridge32
theorem q11EdgeS003G011082E2LogP0_exact : (q11EdgeS003G011082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082E2LogP0 := by
  have hBridge1 : q11EdgeS003G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082E2LogP1_exact : (q11EdgeS003G011082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082E2LogP1 := by
  have hBridge1 : q11EdgeS003G011082E2LogP1 = N3.frac (43185541762156121771689) (3964925000627652942843561) := rfl
  have hBridge2 : q11EdgeS003G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt4 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge8 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge10 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (43185541762156121771689 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1 * 3964925000627652942843561 := rfl
  have hBridge15 : (q11EdgeS003G011082E2LogP0 * (q11EdgeS003G011082E2LogY ^ 2)) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43185541762156121771689 : Int) * 3964925000627652942843561 = (43185541762156121771689 : Int) * 3964925000627652942843561 := rfl
  have hBridge19 : (q11EdgeS003G011082E2LogP0 * (q11EdgeS003G011082E2LogY ^ 2)) = q11EdgeS003G011082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 0 q11EdgeS003G011082E2LogP0 q11EdgeS003G011082E2LogP1 q11EdgeS003G011082E2LogP0_exact hBridge19
theorem q11EdgeS003G011082E2LogP2_exact : (q11EdgeS003G011082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082E2LogP2 := by
  have hBridge1 : q11EdgeS003G011082E2LogP2 = N3.frac (1864991017290930471226489851559631312241912721) (15720630260602193689201960412510182451524519160721) := rfl
  have hBridge2 : q11EdgeS003G011082E2LogP1 = N3.frac (43185541762156121771689) (3964925000627652942843561) := rfl
  have hBridge3 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt4 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge8 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge10 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge9.trans hBridge8
  have hInt11 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15720630260602193689201960412510182451524519160721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43185541762156121771689 : Int) * (43185541762156121771689 : Int) * (15720630260602193689201960412510182451524519160721 : Int) = (1864991017290930471226489851559631312241912721 : Int) * 3964925000627652942843561 * 3964925000627652942843561 := rfl
  have hBridge15 : (q11EdgeS003G011082E2LogP1 * (q11EdgeS003G011082E2LogY ^ 2)) = N3.frac (1864991017290930471226489851559631312241912721) (15720630260602193689201960412510182451524519160721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15720630260602193689201960412510182451524519160721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15720630260602193689201960412510182451524519160721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1864991017290930471226489851559631312241912721 : Int) * 15720630260602193689201960412510182451524519160721 = (1864991017290930471226489851559631312241912721 : Int) * 15720630260602193689201960412510182451524519160721 := rfl
  have hBridge19 : (q11EdgeS003G011082E2LogP1 * (q11EdgeS003G011082E2LogY ^ 2)) = q11EdgeS003G011082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 1 q11EdgeS003G011082E2LogP1 q11EdgeS003G011082E2LogP2 q11EdgeS003G011082E2LogP1_exact hBridge19
theorem q11EdgeS003G011082E2LogP3_exact : (q11EdgeS003G011082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082E2LogP3 := by
  have hBridge1 : q11EdgeS003G011082E2LogP3 = N3.frac (80540647463263507670793447343516834100560051919803401770564626755769) (62331119945885252659581587032517226352347298681515349780352381398918967481) := rfl
  have hBridge2 : q11EdgeS003G011082E2LogP2 = N3.frac (1864991017290930471226489851559631312241912721) (15720630260602193689201960412510182451524519160721) := rfl
  have hBridge3 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt4 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge8 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge10 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge9.trans hBridge8
  have hInt11 : (15720630260602193689201960412510182451524519160721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62331119945885252659581587032517226352347298681515349780352381398918967481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1864991017290930471226489851559631312241912721 : Int) * (43185541762156121771689 : Int) * (62331119945885252659581587032517226352347298681515349780352381398918967481 : Int) = (80540647463263507670793447343516834100560051919803401770564626755769 : Int) * 15720630260602193689201960412510182451524519160721 * 3964925000627652942843561 := rfl
  have hBridge15 : (q11EdgeS003G011082E2LogP2 * (q11EdgeS003G011082E2LogY ^ 2)) = N3.frac (80540647463263507670793447343516834100560051919803401770564626755769) (62331119945885252659581587032517226352347298681515349780352381398918967481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62331119945885252659581587032517226352347298681515349780352381398918967481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62331119945885252659581587032517226352347298681515349780352381398918967481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80540647463263507670793447343516834100560051919803401770564626755769 : Int) * 62331119945885252659581587032517226352347298681515349780352381398918967481 = (80540647463263507670793447343516834100560051919803401770564626755769 : Int) * 62331119945885252659581587032517226352347298681515349780352381398918967481 := rfl
  have hBridge19 : (q11EdgeS003G011082E2LogP2 * (q11EdgeS003G011082E2LogY ^ 2)) = q11EdgeS003G011082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 2 q11EdgeS003G011082E2LogP2 q11EdgeS003G011082E2LogP3 q11EdgeS003G011082E2LogP2_exact hBridge19
theorem q11EdgeS003G011082E2LogP4_exact : (q11EdgeS003G011082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082E2LogP4 := by
  have hBridge1 : q11EdgeS003G011082E2LogP4 = N3.frac (3478191494575859719902601630288819113759403608499333808085240963910194352943961668581623841) (247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841) := rfl
  have hBridge2 : q11EdgeS003G011082E2LogP3 = N3.frac (80540647463263507670793447343516834100560051919803401770564626755769) (62331119945885252659581587032517226352347298681515349780352381398918967481) := rfl
  have hBridge3 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt4 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge8 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge10 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge9.trans hBridge8
  have hInt11 : (62331119945885252659581587032517226352347298681515349780352381398918967481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80540647463263507670793447343516834100560051919803401770564626755769 : Int) * (43185541762156121771689 : Int) * (247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841 : Int) = (3478191494575859719902601630288819113759403608499333808085240963910194352943961668581623841 : Int) * 62331119945885252659581587032517226352347298681515349780352381398918967481 * 3964925000627652942843561 := rfl
  have hBridge15 : (q11EdgeS003G011082E2LogP3 * (q11EdgeS003G011082E2LogY ^ 2)) = N3.frac (3478191494575859719902601630288819113759403608499333808085240963910194352943961668581623841) (247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3478191494575859719902601630288819113759403608499333808085240963910194352943961668581623841 : Int) * 247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841 = (3478191494575859719902601630288819113759403608499333808085240963910194352943961668581623841 : Int) * 247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841 := rfl
  have hBridge19 : (q11EdgeS003G011082E2LogP3 * (q11EdgeS003G011082E2LogY ^ 2)) = q11EdgeS003G011082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 3 q11EdgeS003G011082E2LogP3 q11EdgeS003G011082E2LogP4 q11EdgeS003G011082E2LogP3_exact hBridge19
theorem q11EdgeS003G011082E2LogP5_exact : (q11EdgeS003G011082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082E2LogP5 := by
  have hBridge1 : q11EdgeS003G011082E2LogP5 = N3.frac (150207584045782007829314219330368607419961623559869243246886602635471315978616161935728853959913815603765481237449) (979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801) := rfl
  have hBridge2 : q11EdgeS003G011082E2LogP4 = N3.frac (3478191494575859719902601630288819113759403608499333808085240963910194352943961668581623841) (247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841) := rfl
  have hBridge3 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt4 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge8 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge10 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge9.trans hBridge8
  have hInt11 : (247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3478191494575859719902601630288819113759403608499333808085240963910194352943961668581623841 : Int) * (43185541762156121771689 : Int) * (979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801 : Int) = (150207584045782007829314219330368607419961623559869243246886602635471315978616161935728853959913815603765481237449 : Int) * 247138215790561396266061385463773980903838403149275222830081935748983783097405325764305462229239841 * 3964925000627652942843561 := rfl
  have hBridge15 : (q11EdgeS003G011082E2LogP4 * (q11EdgeS003G011082E2LogY ^ 2)) = N3.frac (150207584045782007829314219330368607419961623559869243246886602635471315978616161935728853959913815603765481237449) (979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150207584045782007829314219330368607419961623559869243246886602635471315978616161935728853959913815603765481237449 : Int) * 979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801 = (150207584045782007829314219330368607419961623559869243246886602635471315978616161935728853959913815603765481237449 : Int) * 979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801 := rfl
  have hBridge19 : (q11EdgeS003G011082E2LogP4 * (q11EdgeS003G011082E2LogY ^ 2)) = q11EdgeS003G011082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 4 q11EdgeS003G011082E2LogP4 q11EdgeS003G011082E2LogP5 q11EdgeS003G011082E2LogP4_exact hBridge19
theorem q11EdgeS003G011082E2LogP6_exact : (q11EdgeS003G011082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082E2LogP6 := by
  have hBridge1 : q11EdgeS003G011082E2LogP6 = N3.frac (6486795893801694493203412044261853375620272844873888431432313524009329413984354078729695072634152470106920722711689147995590225974781361) (3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361) := rfl
  have hBridge2 : q11EdgeS003G011082E2LogP5 = N3.frac (150207584045782007829314219330368607419961623559869243246886602635471315978616161935728853959913815603765481237449) (979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801) := rfl
  have hBridge3 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hInt4 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge8 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge10 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge9.trans hBridge8
  have hInt11 : (979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150207584045782007829314219330368607419961623559869243246886602635471315978616161935728853959913815603765481237449 : Int) * (43185541762156121771689 : Int) * (3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361 : Int) = (6486795893801694493203412044261853375620272844873888431432313524009329413984354078729695072634152470106920722711689147995590225974781361 : Int) * 979884490398508672520266315408477056569680262527192698814010105075551775517151204029763669165133832538840544650822011513801 * 3964925000627652942843561 := rfl
  have hBridge15 : (q11EdgeS003G011082E2LogP5 * (q11EdgeS003G011082E2LogY ^ 2)) = N3.frac (6486795893801694493203412044261853375620272844873888431432313524009329413984354078729695072634152470106920722711689147995590225974781361) (3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6486795893801694493203412044261853375620272844873888431432313524009329413984354078729695072634152470106920722711689147995590225974781361 : Int) * 3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361 = (6486795893801694493203412044261853375620272844873888431432313524009329413984354078729695072634152470106920722711689147995590225974781361 : Int) * 3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361 := rfl
  have hBridge19 : (q11EdgeS003G011082E2LogP5 * (q11EdgeS003G011082E2LogY ^ 2)) = q11EdgeS003G011082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2LogY ^ 2) 5 q11EdgeS003G011082E2LogP5 q11EdgeS003G011082E2LogP6 q11EdgeS003G011082E2LogP5_exact hBridge19
def q11EdgeS003G011082E2LogPositive : QI := ⟨((-1754584866941 : Rat) / 1099511627776), ((-877292433469 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082E2LogPositive_exact : logPos q11EdgeS003G011082E2LogArgument q11EdgeS003G011082E2LogK = q11EdgeS003G011082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082E2LogArgument q11EdgeS003G011082E2LogK q11EdgeS003G011082E2LogDown q11EdgeS003G011082E2LogUp q11EdgeS003G011082E2LogY q11EdgeS003G011082E2LogH0 q11EdgeS003G011082E2LogP6 q11EdgeS003G011082E2LogPositive
    q11EdgeS003G011082E2LogDown_exact q11EdgeS003G011082E2LogUp_exact q11EdgeS003G011082E2LogY_exact q11EdgeS003G011082E2LogH0_exact q11EdgeS003G011082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E2LogDown = N3.frac (891700314893) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082E2LogUp = N3.frac (445850157447) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G011082E2LogY = N3.frac (-207811312883) (1991211942669) := rfl
  have hBridge7 : q11EdgeS003G011082E2LogH0 = N3.frac (14023489843113669057879564393336616761871635897613854411301488207598277811314670010506050608171231815834870438270197735035396) (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755) := rfl
  have hBridge8 : q11EdgeS003G011082E2LogP6 = N3.frac (6486795893801694493203412044261853375620272844873888431432313524009329413984354078729695072634152470106920722711689147995590225974781361) (3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (891700314893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891700314892 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1991211942669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1991211942668 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-207811312883 : Int) * 1 < (0 : Int) * 1991211942669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207811312882 rfl
  have hBridge16 : q11EdgeS003G011082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082E2LogY) = N3.frac (207811312883) (1991211942669) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-207811312883) (1991211942669))
  have hInt18 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-207811312883 : Int) * (14023489843113669057879564393336616761871635897613854411301488207598277811314670010506050608171231815834870438270197735035396 : Int) * (27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 : Int) = (-2914239835498867263521125992675421746241968832202087252182583337152740568219069327121169780099304291319984494509135398809718609235806668 : Int) * 1991211942669 * 13972426992719475515566760423417172843678774113813673668273847794595830873114933835239222689947278723239022581132091645659755 := rfl
  have hBridge22 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0) = N3.frac (-2914239835498867263521125992675421746241968832202087252182583337152740568219069327121169780099304291319984494509135398809718609235806668) (27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2914239835498867263521125992675421746241968832202087252182583337152740568219069327121169780099304291319984494509135398809718609235806668 : Int) * (27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 : Int) = (-5828479670997734527042251985350843492483937664404174504365166674305481136438138654242339560198608582639968989018270797619437218471613336 : Int) * 1 * 27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) = N3.frac (-5828479670997734527042251985350843492483937664404174504365166674305481136438138654242339560198608582639968989018270797619437218471613336) (27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7736193943777603862910226062956663538760274842684113195850964830609972612373643540942806666152427425764280295180415470703785483823434675782520649256463020768509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207811312883 : Int) * (6486795893801694493203412044261853375620272844873888431432313524009329413984354078729695072634152470106920722711689147995590225974781361 : Int) * (7736193943777603862910226062956663538760274842684113195850964830609972612373643540942806666152427425764280295180415470703785483823434675782520649256463020768509 : Int) = (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763 : Int) * 1991211942669 * 3885168513708334382437803981945871975309038444488380070436639920215916677014985120062011771939715270317824750841008522030625096856187138107135485361 := rfl
  have hBridge32 : ((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) = N3.frac (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763) (7736193943777603862910226062956663538760274842684113195850964830609972612373643540942806666152427425764280295180415470703785483823434675782520649256463020768509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1991211942669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-207811312883 : Int) * (-207811312883 : Int) * (3964925000627652942843561 : Int) = (43185541762156121771689 : Int) * 1991211942669 * 1991211942669 := rfl
  have hBridge37 : (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) = N3.frac (43185541762156121771689) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082E2LogY ^ 2) = (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogY) := pow_two q11EdgeS003G011082E2LogY
  have hBridge39 : (q11EdgeS003G011082E2LogY ^ 2) = N3.frac (43185541762156121771689) (3964925000627652942843561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3964925000627652942843561 - (43185541762156121771689 : Int) * 1) * (3964925000627652942843561 : Int) = (3921739458865496821071872 : Int) * 1 * 3964925000627652942843561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2)) = N3.frac (3921739458865496821071872) (3964925000627652942843561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7736193943777603862910226062956663538760274842684113195850964830609972612373643540942806666152427425764280295180415470703785483823434675782520649256463020768509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3964925000627652942843561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7651932141451895353476226427740665514227423219855444994880302147142680686445203694595625047420693370968946881246687771825357634450484851484838296446355812384768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3921739458865496821071872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763 : Int) * 3964925000627652942843561 * (7651932141451895353476226427740665514227423219855444994880302147142680686445203694595625047420693370968946881246687771825357634450484851484838296446355812384768 : Int) = (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763 : Int) * 7736193943777603862910226062956663538760274842684113195850964830609972612373643540942806666152427425764280295180415470703785483823434675782520649256463020768509 * (3921739458865496821071872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))) = N3.frac (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763) (7651932141451895353476226427740665514227423219855444994880302147142680686445203694595625047420693370968946881246687771825357634450484851484838296446355812384768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7651932141451895353476226427740665514227423219855444994880302147142680686445203694595625047420693370968946881246687771825357634450484851484838296446355812384768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3825966070725947676738113213870332757113711609927722497440151073571340343222601847297812523710346685484473440623343885912678817225242425742419148223177906192384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763 : Int) * (3825966070725947676738113213870332757113711609927722497440151073571340343222601847297812523710346685484473440623343885912678817225242425742419148223177906192384 : Int) = (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763 : Int) * 1 * 7651932141451895353476226427740665514227423219855444994880302147142680686445203694595625047420693370968946881246687771825357634450484851484838296446355812384768 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2)))) = N3.frac (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763) (3825966070725947676738113213870332757113711609927722497440151073571340343222601847297812523710346685484473440623343885912678817225242425742419148223177906192384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G011082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G011082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G011082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G011082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((445850157447 : Int) * 1099511627776 - (891700314893 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G011082E2LogUp - q11EdgeS003G011082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (891700314893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (891700314893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (891700314893 : Int) = (1 : Int) * 1099511627776 * (891700314893 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082E2LogUp - q11EdgeS003G011082E2LogDown) / q11EdgeS003G011082E2LogDown) = N3.frac (1) (891700314893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3825966070725947676738113213870332757113711609927722497440151073571340343222601847297812523710346685484473440623343885912678817225242425742419148223177906192384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5828479670997734527042251985350843492483937664404174504365166674305481136438138654242339560198608582639968989018270797619437218471613336 : Int) * 3825966070725947676738113213870332757113711609927722497440151073571340343222601847297812523710346685484473440623343885912678817225242425742419148223177906192384 - (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763 : Int) * 27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095) * (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 : Int) = (-308580012598306250113126921772655497815075107279744575754390494164219258550339558486962385699280274661908361270558095176379012753064693017995634916790295486646147 : Int) * 27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 * 3825966070725947676738113213870332757113711609927722497440151073571340343222601847297812523710346685484473440623343885912678817225242425742419148223177906192384 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))))) = N3.frac (-308580012598306250113126921772655497815075107279744575754390494164219258550339558486962385699280274661908361270558095176379012753064693017995634916790295486646147) (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-308580012598306250113126921772655497815075107279744575754390494164219258550339558486962385699280274661908361270558095176379012753064693017995634916790295486646147 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840) * (140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 : Int) = (-224169479429857016955251268237793158530417134083803206852858445659671368368702052715491266874561384763907326936847438286354678547711471442252992668179456000878707199386825044499 : Int) * 1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))))) + ((q11EdgeS003G011082E2LogK : Rat) * L2.hi)) = N3.frac (-224169479429857016955251268237793158530417134083803206852858445659671368368702052715491266874561384763907326936847438286354678547711471442252992668179456000878707199386825044499) (140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3825966070725947676738113213870332757113711609927722497440151073571340343222601847297812523710346685484473440623343885912678817225242425742419148223177906192384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5828479670997734527042251985350843492483937664404174504365166674305481136438138654242339560198608582639968989018270797619437218471613336 : Int) * 3825966070725947676738113213870332757113711609927722497440151073571340343222601847297812523710346685484473440623343885912678817225242425742419148223177906192384 + (1348029571094983574682672377293270656622494244363916151501214597574455087460517641121553877922359269956916606771115317735547292754301963078287573763 : Int) * 27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095) * (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 : Int) = (-308580012597268267343383784420149840084559288874145255186230278727563323310207228069617787115616678175908144632691269389165253958408321602574822405220014054848637 : Int) * 27822063495973720360702469373275413737477362859767354053299179938964785672543353845382091382795424723690784149804790871053505935740586095 * 3825966070725947676738113213870332757113711609927722497440151073571340343222601847297812523710346685484473440623343885912678817225242425742419148223177906192384 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))))) = N3.frac (-308580012597268267343383784420149840084559288874145255186230278727563323310207228069617787115616678175908144632691269389165253958408321602574822405220014054848637) (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (891700314893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-308580012597268267343383784420149840084559288874145255186230278727563323310207228069617787115616678175908144632691269389165253958408321602574822405220014054848637 : Int) * 891700314893 + (1 : Int) * 1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840) * (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 : Int) = (-308580012595616370497966338517370451362533915691737560398839969794269718699125104895167087397207491910791409304097140817169000762871455120079340672057401100613757 : Int) * 1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 * 891700314893 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))))) + ((q11EdgeS003G011082E2LogUp - q11EdgeS003G011082E2LogDown) / q11EdgeS003G011082E2LogDown)) = N3.frac (-308580012595616370497966338517370451362533915691737560398839969794269718699125104895167087397207491910791409304097140817169000762871455120079340672057401100613757) (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-308580012595616370497966338517370451362533915691737560398839969794269718699125104895167087397207491910791409304097140817169000762871455120079340672057401100613757 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840) * (140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 : Int) = (-224169479429600490044649978762376591093852732575215639372911538395954300061374460827211806886315021488995802392158458059167230376146109209084480616215999746505723958865217932781 : Int) * 1472996937229489855544173587340078111488778969822173161514458163324966032140701711209657821628483473911522274639987396076381344631718333910831372065923493884067840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))))) + ((q11EdgeS003G011082E2LogUp - q11EdgeS003G011082E2LogDown) / q11EdgeS003G011082E2LogDown)) + ((q11EdgeS003G011082E2LogK : Rat) * L2.lo)) = N3.frac (-224169479429600490044649978762376591093852732575215639372911538395954300061374460827211806886315021488995802392158458059167230376146109209084480616215999746505723958865217932781) (140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1754584866941 : Int) * 140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 ≤ (-224169479429857016955251268237793158530417134083803206852858445659671368368702052715491266874561384763907326936847438286354678547711471442252992668179456000878707199386825044499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120271244643769038000948059310915064868333797996058776583162588767902319294432136861900407126719996067521609057458055741132356573562136418976972214242083807701806234380875595776 rfl
  have hInt115 : (-224169479429857016955251268237793158530417134083803206852858445659671368368702052715491266874561384763907326936847438286354678547711471442252992668179456000878707199386825044499 : Int) * 1099511627776 < ((-1754584866941 : Int)+1) * 140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20204690074314329875502821439748512353420177855207432209949037220577870233146380213605595454731751246123017048802949286293537651722281106393756475516550176298193765619124404223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))))) + ((q11EdgeS003G011082E2LogK : Rat) * L2.hi))) = N3.frac (-1754584866941) 1099511627776 := root129_rdn_cert (-1754584866941 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1754584866938 : Int)-1) * 140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 < (-224169479429600490044649978762376591093852732575215639372911538395954300061374460827211806886315021488995802392158458059167230376146109209084480616215999746505723958865217932781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121373696251174524287893495664988634187172208806192602583411215695283525799637690373909114074013035952990262089285475079746915093178445730449197947331536862781364938976939474943 rfl
  have hInt119 : (-224169479429600490044649978762376591093852732575215639372911538395954300061374460827211806886315021488995802392158458059167230376146109209084480616215999746505723958865217932781 : Int) * 1099511627776 ≤ (-1754584866938 : Int) * 140475934718083367876450880750663577221753975851266208793111625988480189527578517075506002581451747313644626106261005027425894225284417525370728689758633984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19102238466908843588557385085674943034581767045073606209700410293196663727940826701596888507438711360654364016975529947678979132105971794921530742427097121218635061023060525056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))))) + ((q11EdgeS003G011082E2LogUp - q11EdgeS003G011082E2LogDown) / q11EdgeS003G011082E2LogDown)) + ((q11EdgeS003G011082E2LogK : Rat) * L2.lo))) = N3.frac (-1754584866938) 1099511627776 := root129_rup_cert (-1754584866938 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082E2LogPositive.lo = N3.frac (-1754584866941) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G011082E2LogPositive.hi = N3.frac (-877292433469) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1754584866941 : Int) * 1099511627776 = (-1754584866941 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))))) + ((q11EdgeS003G011082E2LogK : Rat) * L2.hi))) = q11EdgeS003G011082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1754584866938 : Int) * 549755813888 = (-877292433469 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082E2LogY * q11EdgeS003G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E2LogY) * q11EdgeS003G011082E2LogP6) / ((1 : Rat) - (q11EdgeS003G011082E2LogY ^ 2))))) + ((q11EdgeS003G011082E2LogUp - q11EdgeS003G011082E2LogDown) / q11EdgeS003G011082E2LogDown)) + ((q11EdgeS003G011082E2LogK : Rat) * L2.lo))) = q11EdgeS003G011082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082E2LogValue : QI := ⟨((-1754584866941 : Rat) / 1099511627776), ((-877292433469 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082E2LogValue_exact : logI q11EdgeS003G011082E2LogArgument = q11EdgeS003G011082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082E2LogArgument q11EdgeS003G011082E2LogK q11EdgeS003G011082E2LogPositive q11EdgeS003G011082E2LogValue q11EdgeS003G011082E2LogK_exact q11EdgeS003G011082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E2LogArgument = N3.frac (79203210050606155638088888128983354321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (79203210050606155638088888128983354321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79203210050606155638088888128983354320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082E2LogPositive.lo = N3.frac (-1754584866941) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G011082E2LogPositive.hi = N3.frac (-877292433469) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G011082E2LogValue.lo = N3.frac (-1754584866941) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G011082E2LogValue.hi = N3.frac (-877292433469) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1754584866941 : Int) * 1099511627776 = (-1754584866941 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G011082E2LogPositive.lo = q11EdgeS003G011082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-877292433469 : Int) * 549755813888 = (-877292433469 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G011082E2LogPositive.hi = q11EdgeS003G011082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082E2AtanMagnitude : Rat := ((7435377872962492361 : Rat) / 4890640646875000000)
def q11EdgeS003G011082E2AtanReduced : Rat := ((4890640646875000000 : Rat) / 7435377872962492361)
def q11EdgeS003G011082E2AtanRatio : Rat := ((-2743571031387477083 : Rat) / 44413433432474969444)
def q11EdgeS003G011082E2AtanDown : Rat := ((-33960313553 : Rat) / 549755813888)
def q11EdgeS003G011082E2AtanUp : Rat := ((-67920627105 : Rat) / 1099511627776)
def q11EdgeS003G011082E2AtanIndex : Nat := 3
theorem q11EdgeS003G011082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082E2AtanArgument = q11EdgeS003G011082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082E2AtanArgument = N3.frac (7435377872962492361) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (7435377872962492361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7435377872962492361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082E2AtanMagnitude = N3.frac (7435377872962492361) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7435377872962492361 : Int) * 4890640646875000000 = (7435377872962492361 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082E2AtanArgument = q11EdgeS003G011082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082E2AtanMagnitude = q11EdgeS003G011082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G011082E2AtanMagnitude = N3.frac (7435377872962492361) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (7435377872962492361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2544737226087492360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (7435377872962492361 : Int) = (4890640646875000000 : Int) * 1 * (7435377872962492361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082E2AtanMagnitude) = N3.frac (4890640646875000000) (7435377872962492361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082E2AtanReduced = N3.frac (4890640646875000000) (7435377872962492361) := rfl
  have hInt14 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 7435377872962492361 = (4890640646875000000 : Int) * 7435377872962492361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082E2AtanMagnitude) = q11EdgeS003G011082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082E2AtanIndex_exact : atIdx q11EdgeS003G011082E2AtanReduced = q11EdgeS003G011082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G011082E2AtanReduced = N3.frac (4890640646875000000) (7435377872962492361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7435377872962492361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7435377872962492360 rfl
  have hInt12 : (1 : Int) * 7435377872962492361 ≤ (4890640646875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31689747302037507639 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7435377872962492361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7435377872962492360 rfl
  have hInt24 : (3 : Int) * 7435377872962492361 ≤ (4890640646875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16818991556112522917 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7435377872962492361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7435377872962492360 rfl
  have hInt36 : (5 : Int) * 7435377872962492361 ≤ (4890640646875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1948235810187538195 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G011082E2AtanIndex]
theorem q11EdgeS003G011082E2AtanRatio_exact : (q11EdgeS003G011082E2AtanReduced - (q11EdgeS003G011082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082E2AtanReduced * ((q11EdgeS003G011082E2AtanIndex : Rat) / 4)) = q11EdgeS003G011082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G011082E2AtanReduced = N3.frac (4890640646875000000) (7435377872962492361) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G011082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G011082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G011082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29741511491849969444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 4 - (3 : Int) * 7435377872962492361) * (29741511491849969444 : Int) = (-2743571031387477083 : Int) * 7435377872962492361 * 4 := rfl
  have hBridge16 : (q11EdgeS003G011082E2AtanReduced - ((q11EdgeS003G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2743571031387477083) (29741511491849969444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (3 : Int) * (7435377872962492361 : Int) = (3667980485156250000 : Int) * 7435377872962492361 * 4 := rfl
  have hBridge22 : (q11EdgeS003G011082E2AtanReduced * ((q11EdgeS003G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (3667980485156250000) (7435377872962492361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7435377872962492361 + (3667980485156250000 : Int) * 1) * (7435377872962492361 : Int) = (11103358358118742361 : Int) * 1 * 7435377872962492361 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082E2AtanReduced * ((q11EdgeS003G011082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11103358358118742361) (7435377872962492361) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29741511491849969444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7435377872962492361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44413433432474969444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11103358358118742361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2743571031387477083 : Int) * 7435377872962492361 * (44413433432474969444 : Int) = (-2743571031387477083 : Int) * 29741511491849969444 * (11103358358118742361 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082E2AtanReduced - ((q11EdgeS003G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082E2AtanReduced * ((q11EdgeS003G011082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2743571031387477083) (44413433432474969444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082E2AtanRatio = N3.frac (-2743571031387477083) (44413433432474969444) := rfl
  have hInt35 : (44413433432474969444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44413433432474969444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2743571031387477083 : Int) * 44413433432474969444 = (-2743571031387477083 : Int) * 44413433432474969444 := rfl
  have hBridge38 : ((q11EdgeS003G011082E2AtanReduced - ((q11EdgeS003G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082E2AtanReduced * ((q11EdgeS003G011082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082E2AtanDown_exact : rdn q11EdgeS003G011082E2AtanRatio = q11EdgeS003G011082E2AtanDown := by
  have hBridge1 : q11EdgeS003G011082E2AtanRatio = N3.frac (-2743571031387477083) (44413433432474969444) := rfl
  have hInt2 : 0 < (44413433432474969444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-67920627106 : Int) * 44413433432474969444 ≤ (-2743571031387477083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24361914973441891656 rfl
  have hInt4 : (-2743571031387477083 : Int) * 1099511627776 < ((-67920627106 : Int)+1) * 44413433432474969444 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20051518459033077787 rfl
  have hBridge5 : (rdn q11EdgeS003G011082E2AtanRatio) = N3.frac (-67920627106) 1099511627776 := root129_rdn_cert (-67920627106 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67920627106 : Int) * 549755813888 = (-33960313553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082E2AtanRatio) = q11EdgeS003G011082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082E2AtanUp_exact : rup q11EdgeS003G011082E2AtanRatio = q11EdgeS003G011082E2AtanUp := by
  have hBridge1 : q11EdgeS003G011082E2AtanRatio = N3.frac (-2743571031387477083) (44413433432474969444) := rfl
  have hInt2 : 0 < (44413433432474969444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-67920627105 : Int)-1) * 44413433432474969444 < (-2743571031387477083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24361914973441891655 rfl
  have hInt4 : (-2743571031387477083 : Int) * 1099511627776 ≤ (-67920627105 : Int) * 44413433432474969444 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20051518459033077788 rfl
  have hBridge5 : (rup q11EdgeS003G011082E2AtanRatio) = N3.frac (-67920627105) 1099511627776 := root129_rup_cert (-67920627105 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082E2AtanUp = N3.frac (-67920627105) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67920627105 : Int) * 1099511627776 = (-67920627105 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082E2AtanRatio) = q11EdgeS003G011082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082E2AtanH0 : Rat := ((8726699923498727535801778651952891805015698757047885237387223516497903376100562849835835472514745096930659395839404993637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G011082E2AtanH1 : Rat := ((9614968146034550688020514580956865150056963218403976653038486105554339228045390159914026665231547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G011082E2AtanH2 : Rat := ((19079648331126868957400882534755128729317975609774722349614259688445017637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G011082E2AtanH3 : Rat := ((9016285718007966500705112472654007663329674104575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G011082E2AtanH4 : Rat := ((3314166277870667551087703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G011082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082E2AtanP1 : Rat := ((1153302896618075483809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G011082E2AtanP2 : Rat := ((1330107571347643307229058925413729421148481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G011082E2AtanP3 : Rat := ((1534016914848870529681000017281863562079807240768340910500444129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G011082E2AtanP4 : Rat := ((1769186151356326031026556484857009474539942656153501803802792680409707157341048607361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G011082E2AtanP5 : Rat := ((2040407513015835725950857360072648817191616646176937775764176769559083013042912686159786921466035753718049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G011082E2AtanP6 : Rat := ((2353207895042446897374167278050243550643317002031529720445292467361946993582625910120113091046457680168039415210479106250568641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G011082E2AtanH6_exact : hsum (-q11EdgeS003G011082E2AtanDown ^ 2) 6 0 = q11EdgeS003G011082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge8 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (-1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082E2AtanH5_exact : hsum (-q11EdgeS003G011082E2AtanDown ^ 2) 5 1 = q11EdgeS003G011082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge8 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (-1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1153302896618075483809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH6)) = q11EdgeS003G011082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E2AtanDown ^ 2) 5 0 q11EdgeS003G011082E2AtanH6 q11EdgeS003G011082E2AtanH5 q11EdgeS003G011082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e58ecc6ced9f4bef : q11EdgeS003G011082E2AtanH4 = N3.frac (3314166277870667551087703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanH4_exact : hsum (-q11EdgeS003G011082E2AtanDown ^ 2) 4 2 = q11EdgeS003G011082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge8 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (-1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E2AtanH4 = N3.frac (3314166277870667551087703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e58ecc6ced9f4bef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1153302896618075483809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1153302896618075483809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH5) = N3.frac (-1153302896618075483809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1153302896618075483809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314166277870667551087703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH5)) = N3.frac (3314166277870667551087703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314166277870667551087703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314166277870667551087703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH5)) = q11EdgeS003G011082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E2AtanDown ^ 2) 4 1 q11EdgeS003G011082E2AtanH5 q11EdgeS003G011082E2AtanH4 q11EdgeS003G011082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78c7457103da4579 : q11EdgeS003G011082E2AtanH3 = N3.frac (9016285718007966500705112472654007663329674104575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanH3_exact : hsum (-q11EdgeS003G011082E2AtanDown ^ 2) 3 3 = q11EdgeS003G011082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge8 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (-1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E2AtanH3 = N3.frac (9016285718007966500705112472654007663329674104575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_78c7457103da4579
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E2AtanH4 = N3.frac (3314166277870667551087703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e58ecc6ced9f4bef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1153302896618075483809 : Int) * (3314166277870667551087703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3822237568142186525741061396856217255915500727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH4) = N3.frac (-3822237568142186525741061396856217255915500727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3822237568142186525741061396856217255915500727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9016285718007966500705112472654007663329674104575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH4)) = N3.frac (9016285718007966500705112472654007663329674104575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9016285718007966500705112472654007663329674104575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9016285718007966500705112472654007663329674104575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH4)) = q11EdgeS003G011082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E2AtanDown ^ 2) 3 2 q11EdgeS003G011082E2AtanH4 q11EdgeS003G011082E2AtanH3 q11EdgeS003G011082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ae737637a78a8b0d : q11EdgeS003G011082E2AtanH2 = N3.frac (19079648331126868957400882534755128729317975609774722349614259688445017637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanH2_exact : hsum (-q11EdgeS003G011082E2AtanDown ^ 2) 2 4 = q11EdgeS003G011082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge8 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (-1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E2AtanH2 = N3.frac (19079648331126868957400882534755128729317975609774722349614259688445017637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae737637a78a8b0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E2AtanH3 = N3.frac (9016285718007966500705112472654007663329674104575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_78c7457103da4579
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1153302896618075483809 : Int) * (9016285718007966500705112472654007663329674104575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-10398508435314772273652143095357164975299692216317836259251491985326175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH3) = N3.frac (-10398508435314772273652143095357164975299692216317836259251491985326175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-10398508435314772273652143095357164975299692216317836259251491985326175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19079648331126868957400882534755128729317975609774722349614259688445017637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH3)) = N3.frac (19079648331126868957400882534755128729317975609774722349614259688445017637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19079648331126868957400882534755128729317975609774722349614259688445017637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19079648331126868957400882534755128729317975609774722349614259688445017637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH3)) = q11EdgeS003G011082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E2AtanDown ^ 2) 2 3 q11EdgeS003G011082E2AtanH3 q11EdgeS003G011082E2AtanH2 q11EdgeS003G011082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5e837b9af0dbdc2 : q11EdgeS003G011082E2AtanH1 = N3.frac (9614968146034550688020514580956865150056963218403976653038486105554339228045390159914026665231547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanH1_exact : hsum (-q11EdgeS003G011082E2AtanDown ^ 2) 1 5 = q11EdgeS003G011082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge8 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (-1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E2AtanH1 = N3.frac (9614968146034550688020514580956865150056963218403976653038486105554339228045390159914026665231547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5e837b9af0dbdc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E2AtanH2 = N3.frac (19079648331126868957400882534755128729317975609774722349614259688445017637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae737637a78a8b0d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1153302896618075483809 : Int) * (19079648331126868957400882534755128729317975609774722349614259688445017637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-22004613686742847785149757425293804498207575822327836371018023487316175378984196634884312939333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH2) = N3.frac (-22004613686742847785149757425293804498207575822327836371018023487316175378984196634884312939333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-22004613686742847785149757425293804498207575822327836371018023487316175378984196634884312939333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9614968146034550688020514580956865150056963218403976653038486105554339228045390159914026665231547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH2)) = N3.frac (9614968146034550688020514580956865150056963218403976653038486105554339228045390159914026665231547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9614968146034550688020514580956865150056963218403976653038486105554339228045390159914026665231547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9614968146034550688020514580956865150056963218403976653038486105554339228045390159914026665231547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH2)) = q11EdgeS003G011082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E2AtanDown ^ 2) 1 4 q11EdgeS003G011082E2AtanH2 q11EdgeS003G011082E2AtanH1 q11EdgeS003G011082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f29a2d7c1b58217e : q11EdgeS003G011082E2AtanH0 = N3.frac (8726699923498727535801778651952891805015698757047885237387223516497903376100562849835835472514745096930659395839404993637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanH0_exact : hsum (-q11EdgeS003G011082E2AtanDown ^ 2) 0 6 = q11EdgeS003G011082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge8 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (-1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E2AtanH0 = N3.frac (8726699923498727535801778651952891805015698757047885237387223516497903376100562849835835472514745096930659395839404993637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f29a2d7c1b58217e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E2AtanH1 = N3.frac (9614968146034550688020514580956865150056963218403976653038486105554339228045390159914026665231547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5e837b9af0dbdc2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1153302896618075483809 : Int) * (9614968146034550688020514580956865150056963218403976653038486105554339228045390159914026665231547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-11088970613712174313221280654955992398784223570532215696990028827627883946658575351392212168533795574618427291034522523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH1) = N3.frac (-11088970613712174313221280654955992398784223570532215696990028827627883946658575351392212168533795574618427291034522523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-11088970613712174313221280654955992398784223570532215696990028827627883946658575351392212168533795574618427291034522523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8726699923498727535801778651952891805015698757047885237387223516497903376100562849835835472514745096930659395839404993637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH1)) = N3.frac (8726699923498727535801778651952891805015698757047885237387223516497903376100562849835835472514745096930659395839404993637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8726699923498727535801778651952891805015698757047885237387223516497903376100562849835835472514745096930659395839404993637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8726699923498727535801778651952891805015698757047885237387223516497903376100562849835835472514745096930659395839404993637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082E2AtanDown ^ 2)) * q11EdgeS003G011082E2AtanH1)) = q11EdgeS003G011082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E2AtanDown ^ 2) 0 5 q11EdgeS003G011082E2AtanH1 q11EdgeS003G011082E2AtanH0 q11EdgeS003G011082E2AtanH1_exact hBridge33
theorem q11EdgeS003G011082E2AtanP0_exact : (q11EdgeS003G011082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d0862ea3cefa819 : q11EdgeS003G011082E2AtanP1 = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanP1_exact : (q11EdgeS003G011082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G011082E2AtanP1 = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0d0862ea3cefa819
  have hBridge2 : q11EdgeS003G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge10 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1153302896618075483809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E2AtanP0 * (q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1153302896618075483809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1153302896618075483809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E2AtanP0 * (q11EdgeS003G011082E2AtanDown ^ 2)) = q11EdgeS003G011082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2AtanDown ^ 2) 0 q11EdgeS003G011082E2AtanP0 q11EdgeS003G011082E2AtanP1 q11EdgeS003G011082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_003f1efac13c7cd9 : q11EdgeS003G011082E2AtanP2 = N3.frac (1330107571347643307229058925413729421148481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanP2_exact : (q11EdgeS003G011082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G011082E2AtanP2 = N3.frac (1330107571347643307229058925413729421148481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_003f1efac13c7cd9
  have hBridge2 : q11EdgeS003G011082E2AtanP1 = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0d0862ea3cefa819
  have hBridge3 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge10 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1153302896618075483809 : Int) * (1153302896618075483809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1330107571347643307229058925413729421148481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E2AtanP1 * (q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (1330107571347643307229058925413729421148481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1330107571347643307229058925413729421148481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1330107571347643307229058925413729421148481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E2AtanP1 * (q11EdgeS003G011082E2AtanDown ^ 2)) = q11EdgeS003G011082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2AtanDown ^ 2) 1 q11EdgeS003G011082E2AtanP1 q11EdgeS003G011082E2AtanP2 q11EdgeS003G011082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f787ee05eb4f9fd2 : q11EdgeS003G011082E2AtanP3 = N3.frac (1534016914848870529681000017281863562079807240768340910500444129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanP3_exact : (q11EdgeS003G011082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G011082E2AtanP3 = N3.frac (1534016914848870529681000017281863562079807240768340910500444129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f787ee05eb4f9fd2
  have hBridge2 : q11EdgeS003G011082E2AtanP2 = N3.frac (1330107571347643307229058925413729421148481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_003f1efac13c7cd9
  have hBridge3 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge10 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1330107571347643307229058925413729421148481 : Int) * (1153302896618075483809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1534016914848870529681000017281863562079807240768340910500444129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E2AtanP2 * (q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (1534016914848870529681000017281863562079807240768340910500444129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1534016914848870529681000017281863562079807240768340910500444129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1534016914848870529681000017281863562079807240768340910500444129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E2AtanP2 * (q11EdgeS003G011082E2AtanDown ^ 2)) = q11EdgeS003G011082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2AtanDown ^ 2) 2 q11EdgeS003G011082E2AtanP2 q11EdgeS003G011082E2AtanP3 q11EdgeS003G011082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c221da8e4f8bb9a2 : q11EdgeS003G011082E2AtanP4 = N3.frac (1769186151356326031026556484857009474539942656153501803802792680409707157341048607361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanP4_exact : (q11EdgeS003G011082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G011082E2AtanP4 = N3.frac (1769186151356326031026556484857009474539942656153501803802792680409707157341048607361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c221da8e4f8bb9a2
  have hBridge2 : q11EdgeS003G011082E2AtanP3 = N3.frac (1534016914848870529681000017281863562079807240768340910500444129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f787ee05eb4f9fd2
  have hBridge3 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge10 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1534016914848870529681000017281863562079807240768340910500444129 : Int) * (1153302896618075483809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1769186151356326031026556484857009474539942656153501803802792680409707157341048607361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E2AtanP3 * (q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (1769186151356326031026556484857009474539942656153501803802792680409707157341048607361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1769186151356326031026556484857009474539942656153501803802792680409707157341048607361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1769186151356326031026556484857009474539942656153501803802792680409707157341048607361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E2AtanP3 * (q11EdgeS003G011082E2AtanDown ^ 2)) = q11EdgeS003G011082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2AtanDown ^ 2) 3 q11EdgeS003G011082E2AtanP3 q11EdgeS003G011082E2AtanP4 q11EdgeS003G011082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f6b108087d1baee0 : q11EdgeS003G011082E2AtanP5 = N3.frac (2040407513015835725950857360072648817191616646176937775764176769559083013042912686159786921466035753718049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanP5_exact : (q11EdgeS003G011082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G011082E2AtanP5 = N3.frac (2040407513015835725950857360072648817191616646176937775764176769559083013042912686159786921466035753718049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f6b108087d1baee0
  have hBridge2 : q11EdgeS003G011082E2AtanP4 = N3.frac (1769186151356326031026556484857009474539942656153501803802792680409707157341048607361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c221da8e4f8bb9a2
  have hBridge3 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge10 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1769186151356326031026556484857009474539942656153501803802792680409707157341048607361 : Int) * (1153302896618075483809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2040407513015835725950857360072648817191616646176937775764176769559083013042912686159786921466035753718049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E2AtanP4 * (q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (2040407513015835725950857360072648817191616646176937775764176769559083013042912686159786921466035753718049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2040407513015835725950857360072648817191616646176937775764176769559083013042912686159786921466035753718049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2040407513015835725950857360072648817191616646176937775764176769559083013042912686159786921466035753718049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E2AtanP4 * (q11EdgeS003G011082E2AtanDown ^ 2)) = q11EdgeS003G011082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2AtanDown ^ 2) 4 q11EdgeS003G011082E2AtanP4 q11EdgeS003G011082E2AtanP5 q11EdgeS003G011082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93ef81e4e87585fd : q11EdgeS003G011082E2AtanP6 = N3.frac (2353207895042446897374167278050243550643317002031529720445292467361946993582625910120113091046457680168039415210479106250568641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanP6_exact : (q11EdgeS003G011082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G011082E2AtanP6 = N3.frac (2353207895042446897374167278050243550643317002031529720445292467361946993582625910120113091046457680168039415210479106250568641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_93ef81e4e87585fd
  have hBridge2 : q11EdgeS003G011082E2AtanP5 = N3.frac (2040407513015835725950857360072648817191616646176937775764176769559083013042912686159786921466035753718049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f6b108087d1baee0
  have hBridge3 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33960313553 : Int) * (-33960313553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1153302896618075483809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E2AtanDown ^ 2) = (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanDown) := pow_two q11EdgeS003G011082E2AtanDown
  have hBridge10 : (q11EdgeS003G011082E2AtanDown ^ 2) = N3.frac (1153302896618075483809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2040407513015835725950857360072648817191616646176937775764176769559083013042912686159786921466035753718049 : Int) * (1153302896618075483809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2353207895042446897374167278050243550643317002031529720445292467361946993582625910120113091046457680168039415210479106250568641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E2AtanP5 * (q11EdgeS003G011082E2AtanDown ^ 2)) = N3.frac (2353207895042446897374167278050243550643317002031529720445292467361946993582625910120113091046457680168039415210479106250568641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2353207895042446897374167278050243550643317002031529720445292467361946993582625910120113091046457680168039415210479106250568641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2353207895042446897374167278050243550643317002031529720445292467361946993582625910120113091046457680168039415210479106250568641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E2AtanP5 * (q11EdgeS003G011082E2AtanDown ^ 2)) = q11EdgeS003G011082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E2AtanDown ^ 2) 5 q11EdgeS003G011082E2AtanP5 q11EdgeS003G011082E2AtanP6 q11EdgeS003G011082E2AtanP5_exact hBridge19
def q11EdgeS003G011082E2AtanSeries : QI := ⟨((-1164406840367486993560125785672784650468476242428368019865997291631349353478853867065392294846567967182032743472244226259418853850491288821236080309006531737 : Rat) / (45045 * 2 ^ 507)), ((-1164406840350321014518771407563072228558679762322563217011332629601204088657454218113886740867413741865190406584123866500276014603815563944004695974146442087 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G011082E2AtanShifted : QI := ⟨((1047207431491044208858405434124186282684441650001249422488885463136608193703342236905380326462641870101096542229574493382433610744018186305089327252819703206252210193055927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1047207431492681284192976124540626834524102650132111229448280803872381139685513374809549363173105626822441118135913124527174395928358763014097876830910570612510903839604553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G011082E2AtanPositive : QI := ⟨((1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G011082E2AtanValue : QI := ⟨((1087406304833 : Rat) / 1099511627776), ((1087406304835 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_eca64ec8bf8cffc0 : q11EdgeS003G011082E2AtanSeries.lo = N3.frac (-1164406840367486993560125785672784650468476242428368019865997291631349353478853867065392294846567967182032743472244226259418853850491288821236080309006531737) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9620749aa012428c : q11EdgeS003G011082E2AtanSeries.hi = N3.frac (-1164406840350321014518771407563072228558679762322563217011332629601204088657454218113886740867413741865190406584123866500276014603815563944004695974146442087) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanSeries_exact : atser q11EdgeS003G011082E2AtanRatio = q11EdgeS003G011082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082E2AtanRatio q11EdgeS003G011082E2AtanDown q11EdgeS003G011082E2AtanUp q11EdgeS003G011082E2AtanH0 q11EdgeS003G011082E2AtanP6 q11EdgeS003G011082E2AtanSeries
    q11EdgeS003G011082E2AtanDown_exact q11EdgeS003G011082E2AtanUp_exact q11EdgeS003G011082E2AtanH0_exact q11EdgeS003G011082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E2AtanDown = N3.frac (-33960313553) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G011082E2AtanUp = N3.frac (-67920627105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082E2AtanH0 = N3.frac (8726699923498727535801778651952891805015698757047885237387223516497903376100562849835835472514745096930659395839404993637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f29a2d7c1b58217e
  have hBridge7 : q11EdgeS003G011082E2AtanP6 = N3.frac (2353207895042446897374167278050243550643317002031529720445292467361946993582625910120113091046457680168039415210479106250568641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_93ef81e4e87585fd
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-33960313553 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33960313552 rfl
  have hBridge11 : q11EdgeS003G011082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-33960313553 : Int) * (8726699923498727535801778651952891805015698757047885237387223516497903376100562849835835472514745096930659395839404993637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-296361465684957899912343436275421861483417267876738551297229949096364067119472400840208227222320656907634570981751737216866489862261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanH0) = N3.frac (-296361465684957899912343436275421861483417267876738551297229949096364067119472400840208227222320656907634570981751737216866489862261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G011082E2AtanDown) = N3.frac (33960313553) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-33960313553) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (33960313553 : Int) * (2353207895042446897374167278050243550643317002031529720445292467361946993582625910120113091046457680168039415210479106250568641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (79915677971036610879178733124858805467863080252966687298560566974400738642631654720781036463757739708451608269810627939624513232909091473 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G011082E2AtanDown) * q11EdgeS003G011082E2AtanP6) = N3.frac (79915677971036610879178733124858805467863080252966687298560566974400738642631654720781036463757739708451608269810627939624513232909091473) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (79915677971036610879178733124858805467863080252966687298560566974400738642631654720781036463757739708451608269810627939624513232909091473 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (79915677971036610879178733124858805467863080252966687298560566974400738642631654720781036463757739708451608269810627939624513232909091473 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G011082E2AtanDown) * q11EdgeS003G011082E2AtanP6) / (13 : Rat)) = N3.frac (79915677971036610879178733124858805467863080252966687298560566974400738642631654720781036463757739708451608269810627939624513232909091473) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-296361465684957899912343436275421861483417267876738551297229949096364067119472400840208227222320656907634570981751737216866489862261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (79915677971036610879178733124858805467863080252966687298560566974400738642631654720781036463757739708451608269810627939624513232909091473 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1164406840367486993560125785672784650468476242428368019865997291631349353478853867065392294846567967182032743472244226259418853850491288821236080309006531737 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanH0) - (((-q11EdgeS003G011082E2AtanDown) * q11EdgeS003G011082E2AtanP6) / (13 : Rat))) = N3.frac (-1164406840367486993560125785672784650468476242428368019865997291631349353478853867065392294846567967182032743472244226259418853850491288821236080309006531737) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-296361465684957899912343436275421861483417267876738551297229949096364067119472400840208227222320656907634570981751737216866489862261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (79915677971036610879178733124858805467863080252966687298560566974400738642631654720781036463757739708451608269810627939624513232909091473 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1164406840367486439744477446389071257759855687156846127574851138572206374454124734468273501409200752169450049631108046689773544062839667223359376249002623847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanH0) + (((-q11EdgeS003G011082E2AtanDown) * q11EdgeS003G011082E2AtanP6) / (13 : Rat))) = N3.frac (-1164406840367486439744477446389071257759855687156846127574851138572206374454124734468273501409200752169450049631108046689773544062839667223359376249002623847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-67920627105 : Int) * 549755813888 - (-33960313553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G011082E2AtanUp - q11EdgeS003G011082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1164406840367486439744477446389071257759855687156846127574851138572206374454124734468273501409200752169450049631108046689773544062839667223359376249002623847 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1164406840350321014518771407563072228558679762322563217011332629601204088657454218113886740867413741865190406584123866500276014603815563944004695974146442087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanH0) + (((-q11EdgeS003G011082E2AtanDown) * q11EdgeS003G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G011082E2AtanUp - q11EdgeS003G011082E2AtanDown)) = N3.frac (-1164406840350321014518771407563072228558679762322563217011332629601204088657454218113886740867413741865190406584123866500276014603815563944004695974146442087) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G011082E2AtanSeries.lo = N3.frac (-1164406840367486993560125785672784650468476242428368019865997291631349353478853867065392294846567967182032743472244226259418853850491288821236080309006531737) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eca64ec8bf8cffc0
  have hBridge53 : q11EdgeS003G011082E2AtanSeries.hi = N3.frac (-1164406840350321014518771407563072228558679762322563217011332629601204088657454218113886740867413741865190406584123866500276014603815563944004695974146442087) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9620749aa012428c
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1164406840367486993560125785672784650468476242428368019865997291631349353478853867065392294846567967182032743472244226259418853850491288821236080309006531737 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1164406840367486993560125785672784650468476242428368019865997291631349353478853867065392294846567967182032743472244226259418853850491288821236080309006531737 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanH0) - (((-q11EdgeS003G011082E2AtanDown) * q11EdgeS003G011082E2AtanP6) / (13 : Rat))) = q11EdgeS003G011082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1164406840350321014518771407563072228558679762322563217011332629601204088657454218113886740867413741865190406584123866500276014603815563944004695974146442087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1164406840350321014518771407563072228558679762322563217011332629601204088657454218113886740867413741865190406584123866500276014603815563944004695974146442087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G011082E2AtanDown * q11EdgeS003G011082E2AtanH0) + (((-q11EdgeS003G011082E2AtanDown) * q11EdgeS003G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G011082E2AtanUp - q11EdgeS003G011082E2AtanDown)) = q11EdgeS003G011082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e23d874b259258b7 : q11EdgeS003G011082E2AtanShifted.lo = N3.frac (1047207431491044208858405434124186282684441650001249422488885463136608193703342236905380326462641870101096542229574493382433610744018186305089327252819703206252210193055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_facfcc1aadfdc6e6 : q11EdgeS003G011082E2AtanShifted.hi = N3.frac (1047207431492681284192976124540626834524102650132111229448280803872381139685513374809549363173105626822441118135913124527174395928358763014097876830910570612510903839604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanShifted_exact : atanS q11EdgeS003G011082E2AtanReduced = q11EdgeS003G011082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082E2AtanReduced q11EdgeS003G011082E2AtanRatio q11EdgeS003G011082E2AtanIndex q11EdgeS003G011082E2AtanSeries q11EdgeS003G011082E2AtanShifted
    q11EdgeS003G011082E2AtanIndex_exact q11EdgeS003G011082E2AtanRatio_exact q11EdgeS003G011082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G011082E2AtanSeries.lo = N3.frac (-1164406840367486993560125785672784650468476242428368019865997291631349353478853867065392294846567967182032743472244226259418853850491288821236080309006531737) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eca64ec8bf8cffc0
  have hBridge9 : q11EdgeS003G011082E2AtanSeries.hi = N3.frac (-1164406840350321014518771407563072228558679762322563217011332629601204088657454218113886740867413741865190406584123866500276014603815563944004695974146442087) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9620749aa012428c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1164406840367486993560125785672784650468476242428368019865997291631349353478853867065392294846567967182032743472244226259418853850491288821236080309006531737 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1047207431491044208858405434124186282684441650001249422488885463136608193703342236905380326462641870101096542229574493382433610744018186305089327252819703206252210193055927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G011082E2AtanSeries.lo) = N3.frac (1047207431491044208858405434124186282684441650001249422488885463136608193703342236905380326462641870101096542229574493382433610744018186305089327252819703206252210193055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1164406840350321014518771407563072228558679762322563217011332629601204088657454218113886740867413741865190406584123866500276014603815563944004695974146442087 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1047207431492681284192976124540626834524102650132111229448280803872381139685513374809549363173105626822441118135913124527174395928358763014097876830910570612510903839604553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G011082E2AtanSeries.hi) = N3.frac (1047207431492681284192976124540626834524102650132111229448280803872381139685513374809549363173105626822441118135913124527174395928358763014097876830910570612510903839604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G011082E2AtanShifted.lo = N3.frac (1047207431491044208858405434124186282684441650001249422488885463136608193703342236905380326462641870101096542229574493382433610744018186305089327252819703206252210193055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e23d874b259258b7
  have hBridge21 : q11EdgeS003G011082E2AtanShifted.hi = N3.frac (1047207431492681284192976124540626834524102650132111229448280803872381139685513374809549363173105626822441118135913124527174395928358763014097876830910570612510903839604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_facfcc1aadfdc6e6
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1047207431491044208858405434124186282684441650001249422488885463136608193703342236905380326462641870101096542229574493382433610744018186305089327252819703206252210193055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1047207431491044208858405434124186282684441650001249422488885463136608193703342236905380326462641870101096542229574493382433610744018186305089327252819703206252210193055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G011082E2AtanSeries.lo) = q11EdgeS003G011082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1047207431492681284192976124540626834524102650132111229448280803872381139685513374809549363173105626822441118135913124527174395928358763014097876830910570612510903839604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1047207431492681284192976124540626834524102650132111229448280803872381139685513374809549363173105626822441118135913124527174395928358763014097876830910570612510903839604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G011082E2AtanSeries.hi) = q11EdgeS003G011082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G011082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_03b6b0b7b977aa82 : q11EdgeS003G011082E2AtanPositive.lo = N3.frac (1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e331a6c3213cc01d : q11EdgeS003G011082E2AtanPositive.hi = N3.frac (1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E2AtanPositive_exact : atanP q11EdgeS003G011082E2AtanMagnitude = q11EdgeS003G011082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082E2AtanMagnitude q11EdgeS003G011082E2AtanReduced q11EdgeS003G011082E2AtanShifted q11EdgeS003G011082E2AtanPositive
    q11EdgeS003G011082E2AtanReduced_exact q11EdgeS003G011082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E2AtanMagnitude = N3.frac (7435377872962492361) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (7435377872962492361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2544737226087492360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082E2AtanShifted.lo = N3.frac (1047207431491044208858405434124186282684441650001249422488885463136608193703342236905380326462641870101096542229574493382433610744018186305089327252819703206252210193055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e23d874b259258b7
  have hBridge24 : q11EdgeS003G011082E2AtanShifted.hi = N3.frac (1047207431492681284192976124540626834524102650132111229448280803872381139685513374809549363173105626822441118135913124527174395928358763014097876830910570612510903839604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_facfcc1aadfdc6e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1047207431492681284192976124540626834524102650132111229448280803872381139685513374809549363173105626822441118135913124527174395928358763014097876830910570612510903839604553 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082E2AtanShifted.hi) = N3.frac (1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1047207431491044208858405434124186282684441650001249422488885463136608193703342236905380326462641870101096542229574493382433610744018186305089327252819703206252210193055927 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082E2AtanShifted.lo) = N3.frac (1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082E2AtanPositive.lo = N3.frac (1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03b6b0b7b977aa82
  have hBridge46 : q11EdgeS003G011082E2AtanPositive.hi = N3.frac (1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e331a6c3213cc01d
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082E2AtanShifted.hi) = q11EdgeS003G011082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082E2AtanShifted.lo) = q11EdgeS003G011082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082E2AtanValue_exact : atanI q11EdgeS003G011082E2AtanArgument = q11EdgeS003G011082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082E2AtanArgument q11EdgeS003G011082E2AtanMagnitude q11EdgeS003G011082E2AtanPositive q11EdgeS003G011082E2AtanValue
    q11EdgeS003G011082E2AtanMagnitude_exact q11EdgeS003G011082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E2AtanArgument = N3.frac (7435377872962492361) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (7435377872962492361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7435377872962492361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082E2AtanPositive.lo = N3.frac (1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03b6b0b7b977aa82
  have hBridge10 : q11EdgeS003G011082E2AtanPositive.hi = N3.frac (1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e331a6c3213cc01d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1087406304833 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 898596554966273643890405391076608598364208353761003786627179847703362253798854748679256603583344688818482806319225886922976502519951998333627402060390697478395831204708352 rfl
  have hInt13 : (1780108605917047344954114772415598563050291003912313399200130124676522321518673838643649605051978278388334861600152927036574287599440565038527095334447698936254345151135927 : Int) * 1099511627776 < ((1087406304833 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 901328737180719892910670413288616057539095368944194619650589435449596081882890433507229008096591257944965566319030258079589309505309324055132162456985302521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS003G011082E2AtanPositive.lo) = N3.frac (1087406304833) 1099511627776 := root129_rdn_cert (1087406304833 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1087406304835 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 898654638620233672228710119436272640196802453790116428487850064267866238344589582949393896212586608656860333633034716623198580992303224034667044895490746286329696782123007 rfl
  have hInt17 : (1780108605918684420297685089292774082573957383065001329439041984025821259532233822963583433440850761020611865564891237915132314646972422472548473972664872954456836620271433 : Int) * 1099511627776 ≤ (1087406304835 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 901270653526759864572365684928952015706501268915081977789919218885092097337155599237091715467349338106588039005221428379367231032958098354092519621885253713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS003G011082E2AtanPositive.hi) = N3.frac (1087406304835) 1099511627776 := root129_rup_cert (1087406304835 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082E2AtanValue.lo = N3.frac (1087406304833) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082E2AtanValue.hi = N3.frac (1087406304835) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087406304833 : Int) * 1099511627776 = (1087406304833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082E2AtanPositive.lo) = q11EdgeS003G011082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1087406304835 : Int) * 1099511627776 = (1087406304835 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082E2AtanPositive.hi) = q11EdgeS003G011082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082E2 : EV := ⟨⟨((-474590398153 : Rat) / 1099511627776), ((-237295199075 : Rat) / 549755813888)⟩, ⟨((-1754584866941 : Rat) / 2199023255552), ((-877292433469 : Rat) / 1099511627776)⟩, ⟨((1087406304833 : Rat) / 1099511627776), ((1087406304835 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082E2AtU_exact : edge q11EdgeS003G011082E2U q11EdgeS003G011082Y = q11EdgeS003G011082E2 := by
  refine q11Edge082_exact q11EdgeS003G011082E2U q11EdgeS003G011082Y q11EdgeS003G011082E2LogArgument q11EdgeS003G011082E2AtanArgument q11EdgeS003G011082E2LogValue q11EdgeS003G011082E2AtanValue q11EdgeS003G011082E2
    q11EdgeS003G011082E2LogArgument_exact q11EdgeS003G011082E2AtanArgument_exact q11EdgeS003G011082E2LogValue_exact q11EdgeS003G011082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E2U = N3.frac (7435377872962492361) (19764773452254445000) := rfl
  have hBridge5 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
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
  have hInt17 : 0 < (19764773452254445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19764773452254444999 rfl
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (7435377872962492361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7435377872962492361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082E2LogValue.lo = N3.frac (-1754584866941) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G011082E2LogValue.hi = N3.frac (-877292433469) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1754584866941 : Int) * (2199023255552 : Int) = (-1754584866941 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.lo) = N3.frac (-1754584866941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-877292433469 : Int) * (1099511627776 : Int) = (-877292433469 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.hi) = N3.frac (-877292433469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082E2AtanValue.lo = N3.frac (1087406304833) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082E2AtanValue.hi = N3.frac (1087406304835) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1754584866941 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3953608122493 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3953608122493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7435377872962492361 : Int) * (-3953608122493 : Int) * (43463196462224311677762928640000 : Int) = (-29396570352349235291183064775973 : Int) * 19764773452254445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.lo) - (1 : Rat))) = N3.frac (-29396570352349235291183064775973) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1087406304833 : Int) * (543289955777803895972036608 : Int) = (132952836852110413971171875 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082E2AtanValue.lo) = N3.frac (132952836852110413971171875) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-29396570352349235291183064775973 : Int) * 543289955777803895972036608 + (132952836852110413971171875 : Int) * 43463196462224311677762928640000) * (43463196462224311677762928640000 : Int) = (-18760343404180402173489314775973 : Int) * 43463196462224311677762928640000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E2AtanValue.lo)) = N3.frac (-18760343404180402173489314775973) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-877292433469 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1976804061245 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1976804061245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4346319646222431167776292864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7435377872962492361 : Int) * (-1976804061245 : Int) * (4346319646222431167776292864000 : Int) = (-2939657035232692915756417729889 : Int) * 19764773452254445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2939657035232692915756417729889) (4346319646222431167776292864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1087406304835 : Int) * (543289955777803895972036608 : Int) = (132952836852354946003515625 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082E2AtanValue.hi) = N3.frac (132952836852354946003515625) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4346319646222431167776292864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4346319646222431167776292864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2939657035232692915756417729889 : Int) * 543289955777803895972036608 + (132952836852354946003515625 : Int) * 4346319646222431167776292864000) * (4346319646222431167776292864000 : Int) = (-1876034340413853347728292729889 : Int) * 4346319646222431167776292864000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E2AtanValue.hi)) = N3.frac (-1876034340413853347728292729889) (4346319646222431167776292864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43463196462224311677762928640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-474590398153 : Int) * 43463196462224311677762928640000 ≤ (-18760343404180402173489314775973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41958026214310896528004797693952 rfl
  have hInt80 : (-18760343404180402173489314775973 : Int) * 1099511627776 < ((-474590398153 : Int)+1) * 43463196462224311677762928640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1505170247913415149758130946047 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E2AtanValue.lo))) = N3.frac (-474590398153) 1099511627776 := root129_rdn_cert (-474590398153 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4346319646222431167776292864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-474590398150 : Int)-1) * 4346319646222431167776292864000 < (-1876034340413853347728292729889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106675160860620414859016667135 rfl
  have hInt84 : (-1876034340413853347728292729889 : Int) * 1099511627776 ≤ (-474590398150 : Int) * 4346319646222431167776292864000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4239644485361810752917276196864 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E2AtanValue.hi))) = N3.frac (-474590398150) 1099511627776 := root129_rup_cert (-474590398150 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082E2.g.lo = N3.frac (-474590398153) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-474590398153 : Int) * 1099511627776 = (-474590398153 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E2AtanValue.lo))) = q11EdgeS003G011082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082E2.g.hi = N3.frac (-237295199075) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-474590398150 : Int) * 549755813888 = (-237295199075 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E2AtanValue.hi))) = q11EdgeS003G011082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082E2.l.lo = N3.frac (-1754584866941) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1754584866941 : Int) * 2199023255552 = (-1754584866941 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.lo) = q11EdgeS003G011082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082E2.l.hi = N3.frac (-877292433469) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-877292433469 : Int) * 1099511627776 = (-877292433469 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E2LogValue.hi) = q11EdgeS003G011082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082E2.a.lo = N3.frac (1087406304833) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1087406304833 : Int) * 1099511627776 = (1087406304833 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082E2AtanValue.lo = q11EdgeS003G011082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082E2.a.hi = N3.frac (1087406304835) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1087406304835 : Int) * 1099511627776 = (1087406304835 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082E2AtanValue.hi = q11EdgeS003G011082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082E2_exact : edge (q11EdgeS003G011082X - 2) q11EdgeS003G011082Y = q11EdgeS003G011082E2 := by
  rw [q11EdgeS003G011082E2U_exact]
  exact q11EdgeS003G011082E2AtU_exact

end Li2Lean.P0.Q11Data
end
