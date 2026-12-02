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
def q11EdgeS003G011082P01U : Rat := ((19776567366437982743 : Rat) / 9882386726127222500)
def q11EdgeS003G011082P01LogArgument : Rat := ((397092208283476248012178165009165804049 : Rat) / 97661567404735522966513255564506250000)
def q11EdgeS003G011082P01AtanArgument : Rat := ((19776567366437982743 : Rat) / 2445320323437500000)
theorem q11EdgeS003G011082P01U_exact : q11EdgeS003G011082X - pinnedEdge 1 = q11EdgeS003G011082P01U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 32 - (12 : Int) * 19764773452254445000) * (9882386726127222500 : Int) = (19776567366437982743 : Int) * 19764773452254445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G011082X - pinnedEdge 1) = N3.frac (19776567366437982743) (9882386726127222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082P01U = N3.frac (19776567366437982743) (9882386726127222500) := rfl
  have hInt9 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19776567366437982743 : Int) * 9882386726127222500 = (19776567366437982743 : Int) * 9882386726127222500 := rfl
  have hBridge12 : (q11EdgeS003G011082X - pinnedEdge 1) = q11EdgeS003G011082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082P01LogArgument_exact : q11EdgeS003G011082P01U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082P01LogArgument := by
  have hBridge1 : q11EdgeS003G011082P01U = N3.frac (19776567366437982743) (9882386726127222500) := rfl
  have hInt2 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19776567366437982743 : Int) * (19776567366437982743 : Int) * (97661567404735522966513255564506250000 : Int) = (391112616799259768400361758759165804049 : Int) * 9882386726127222500 * 9882386726127222500 := rfl
  have hBridge6 : (q11EdgeS003G011082P01U * q11EdgeS003G011082P01U) = N3.frac (391112616799259768400361758759165804049) (97661567404735522966513255564506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01U ^ 2) = (q11EdgeS003G011082P01U * q11EdgeS003G011082P01U) := pow_two q11EdgeS003G011082P01U
  have hBridge8 : (q11EdgeS003G011082P01U ^ 2) = N3.frac (391112616799259768400361758759165804049) (97661567404735522966513255564506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((391112616799259768400361758759165804049 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 97661567404735522966513255564506250000) * (97661567404735522966513255564506250000 : Int) = (397092208283476248012178165009165804049 : Int) * 97661567404735522966513255564506250000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082P01U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (397092208283476248012178165009165804049) (97661567404735522966513255564506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082P01LogArgument = N3.frac (397092208283476248012178165009165804049) (97661567404735522966513255564506250000) := rfl
  have hInt23 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (397092208283476248012178165009165804049 : Int) * 97661567404735522966513255564506250000 = (397092208283476248012178165009165804049 : Int) * 97661567404735522966513255564506250000 := rfl
  have hBridge26 : ((q11EdgeS003G011082P01U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082P01AtanArgument_exact : q11EdgeS003G011082P01U / q11EdgeS003G011082Y = q11EdgeS003G011082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G011082P01U = N3.frac (19776567366437982743) (9882386726127222500) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19776567366437982743 : Int) * 3952954690450889 * (2445320323437500000 : Int) = (19776567366437982743 : Int) * 9882386726127222500 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082P01U / q11EdgeS003G011082Y) = N3.frac (19776567366437982743) (2445320323437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082P01AtanArgument = N3.frac (19776567366437982743) (2445320323437500000) := rfl
  have hInt10 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19776567366437982743 : Int) * 2445320323437500000 = (19776567366437982743 : Int) * 2445320323437500000 := rfl
  have hBridge13 : (q11EdgeS003G011082P01U / q11EdgeS003G011082Y) = q11EdgeS003G011082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082P01LogK : Int := 2
def q11EdgeS003G011082P01LogDown : Rat := ((1117654344255 : Rat) / 1099511627776)
def q11EdgeS003G011082P01LogUp : Rat := ((17463349129 : Rat) / 17179869184)
def q11EdgeS003G011082P01LogY : Rat := ((18142716479 : Rat) / 2217165972031)
theorem q11EdgeS003G011082P01LogK_exact : logRed q11EdgeS003G011082P01LogArgument = q11EdgeS003G011082P01LogK := by
  have hBridge1 : q11EdgeS003G011082P01LogArgument = N3.frac (397092208283476248012178165009165804049) (97661567404735522966513255564506250000) := rfl
  have hInt2 : (97661567404735522966513255564506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-45641908647141139240265124688761081551 : Int) * 397092208283476248012178165009165804049 + (185580129180756379301101745452575532124 : Int) * 97661567404735522966513255564506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082P01LogArgument.num = (397092208283476248012178165009165804049 : Int) ∧ q11EdgeS003G011082P01LogArgument.den = (97661567404735522966513255564506250000 : Nat) := N3.canonical hInt2 (-45641908647141139240265124688761081551) (185580129180756379301101745452575532124) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 397092208283476248012178165009165804049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (397092208283476248012178165009165804049 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 397092208283476248012178165009165804049 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 97661567404735522966513255564506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97661567404735522966513255564506250000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97661567404735522966513255564506250000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (397092208283476248012178165009165804049 : Int) * 1 * (390646269618942091866053022258025000000 : Int) = (397092208283476248012178165009165804049 : Int) * 97661567404735522966513255564506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082P01LogArgument / pow2z (2 : Int)) = N3.frac (397092208283476248012178165009165804049) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (397092208283476248012178165009165804049 : Int) * 3 ≤ (4 : Int) * 390646269618942091866053022258025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371308453625339623427677594004602587853 rfl
  have hBridge42 : (q11EdgeS003G011082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt45 : (2 : Int) * 390646269618942091866053022258025000000 ≤ (397092208283476248012178165009165804049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 409984085612544560304428450511447412147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G011082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G011082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 397092208283476248012178165009165804049 : Int) - (Nat.log2 97661567404735522966513255564506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G011082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G011082P01LogDown_exact : rdn (q11EdgeS003G011082P01LogArgument / pow2z q11EdgeS003G011082P01LogK) = q11EdgeS003G011082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P01LogArgument = N3.frac (397092208283476248012178165009165804049) (97661567404735522966513255564506250000) := rfl
  have hInt10 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (397092208283476248012178165009165804049 : Int) * 1 * (390646269618942091866053022258025000000 : Int) = (397092208283476248012178165009165804049 : Int) * 97661567404735522966513255564506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P01LogArgument / pow2z q11EdgeS003G011082P01LogK) = N3.frac (397092208283476248012178165009165804049) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390646269618942091866053022258025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1117654344255 : Int) * 390646269618942091866053022258025000000 ≤ (397092208283476248012178165009165804049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310747884331638593698768383395466665024 rfl
  have hInt18 : (397092208283476248012178165009165804049 : Int) * 1099511627776 < ((1117654344255 : Int)+1) * 390646269618942091866053022258025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79898385287303498167284638862558334975 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082P01LogArgument / pow2z q11EdgeS003G011082P01LogK)) = N3.frac (1117654344255) 1099511627776 := root129_rdn_cert (1117654344255 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P01LogDown = N3.frac (1117654344255) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1117654344255 : Int) * 1099511627776 = (1117654344255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082P01LogArgument / pow2z q11EdgeS003G011082P01LogK)) = q11EdgeS003G011082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P01LogUp_exact : rup (q11EdgeS003G011082P01LogArgument / pow2z q11EdgeS003G011082P01LogK) = q11EdgeS003G011082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P01LogArgument = N3.frac (397092208283476248012178165009165804049) (97661567404735522966513255564506250000) := rfl
  have hInt10 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (397092208283476248012178165009165804049 : Int) * 1 * (390646269618942091866053022258025000000 : Int) = (397092208283476248012178165009165804049 : Int) * 97661567404735522966513255564506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P01LogArgument / pow2z q11EdgeS003G011082P01LogK) = N3.frac (397092208283476248012178165009165804049) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390646269618942091866053022258025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1117654344256 : Int)-1) * 390646269618942091866053022258025000000 < (397092208283476248012178165009165804049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310747884331638593698768383395466665023 rfl
  have hInt18 : (397092208283476248012178165009165804049 : Int) * 1099511627776 ≤ (1117654344256 : Int) * 390646269618942091866053022258025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79898385287303498167284638862558334976 rfl
  have hBridge19 : (rup (q11EdgeS003G011082P01LogArgument / pow2z q11EdgeS003G011082P01LogK)) = N3.frac (1117654344256) 1099511627776 := root129_rup_cert (1117654344256 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P01LogUp = N3.frac (17463349129) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1117654344256 : Int) * 17179869184 = (17463349129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082P01LogArgument / pow2z q11EdgeS003G011082P01LogK)) = q11EdgeS003G011082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P01LogY_exact : logCoordinate q11EdgeS003G011082P01LogDown = q11EdgeS003G011082P01LogY := by
  have hBridge1 : q11EdgeS003G011082P01LogDown = N3.frac (1117654344255) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1117654344255 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (18142716479 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082P01LogDown - (1 : Rat)) = N3.frac (18142716479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1117654344255 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2217165972031 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082P01LogDown + (1 : Rat)) = N3.frac (2217165972031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18142716479 : Int) * 1099511627776 * (2217165972031 : Int) = (18142716479 : Int) * 1099511627776 * (2217165972031 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082P01LogDown - (1 : Rat)) / (q11EdgeS003G011082P01LogDown + (1 : Rat))) = N3.frac (18142716479) (2217165972031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082P01LogDown = ((q11EdgeS003G011082P01LogDown - (1 : Rat)) / (q11EdgeS003G011082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082P01LogDown = N3.frac (18142716479) (2217165972031) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt23 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18142716479 : Int) * 2217165972031 = (18142716479 : Int) * 2217165972031 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082P01LogDown = q11EdgeS003G011082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082P01LogH0 : Rat := ((9947065526220473045258703440599861842431795090586369523850141944303235426181237125075297221605355850878832393035245139237722988 : Rat) / 9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465)
def q11EdgeS003G011082P01LogH1 : Rat := ((674504838995571113018973795152341410656507859703638362305405602570775629490875090281327476955349407203 : Rat) / 2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065)
def q11EdgeS003G011082P01LogH2 : Rat := ((82327179016585423837462643297112555132865949993523901476862815466054132594528 : Rat) / 411616207370019891773487033172580586773667499848447805291514003155502360134665)
def q11EdgeS003G011082P01LogH3 : Rat := ((2392492755849280100252140289431847947005732166744559 : Rat) / 16746577095942299412486177405947534586238985605744053)
def q11EdgeS003G011082P01LogH4 : Rat := ((54077036846304996220331540 : Rat) / 486666669805684738352231139)
def q11EdgeS003G011082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P01LogP1 : Rat := ((329158161237378157441 : Rat) / 4915824947532169074264961)
def q11EdgeS003G011082P01LogP2 : Rat := ((108345095109171836586044441632084183668481 : Rat) / 24165334914779652831870385867168159576102432331521)
def q11EdgeS003G011082P01LogP3 : Rat := ((35662672285223855008440017980133849902667253971263643767317121 : Rat) / 118792556239543980309808667582274339617220057676319712926843868154546135681)
def q11EdgeS003G011082P01LogP4 : Rat := ((11738659634215491024397411309270223539705066144549897767634969172092022918912847361 : Rat) / 583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441)
def q11EdgeS003G011082P01LogP5 : Rat := ((3863875620589805098099774338630520106313011120744778027899016268343610933109246596406337378417059363201 : Rat) / 2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801)
def q11EdgeS003G011082P01LogP6 : Rat := ((1271826194523273656835754651674845939549522481000986097863384668482275665037623602134674878439957290043120146239170179728641 : Rat) / 14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761)
theorem q11EdgeS003G011082P01LogH6_exact : hsum (q11EdgeS003G011082P01LogY ^ 2) 6 0 = q11EdgeS003G011082P01LogH6 := by
  have hBridge1 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt2 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge6 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge8 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082P01LogH5_exact : hsum (q11EdgeS003G011082P01LogY ^ 2) 5 1 = q11EdgeS003G011082P01LogH5 := by
  have hBridge1 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt2 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge6 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge8 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (329158161237378157441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4915824947532169074264961 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH6)) = q11EdgeS003G011082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 5 0 q11EdgeS003G011082P01LogH6 q11EdgeS003G011082P01LogH5 q11EdgeS003G011082P01LogH6_exact hBridge32
theorem q11EdgeS003G011082P01LogH4_exact : hsum (q11EdgeS003G011082P01LogY ^ 2) 4 2 = q11EdgeS003G011082P01LogH4 := by
  have hBridge1 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt2 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge6 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge8 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P01LogH4 = N3.frac (54077036846304996220331540) (486666669805684738352231139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54074074422853859816914571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (329158161237378157441 : Int) * (1 : Int) * (54074074422853859816914571 : Int) = (329158161237378157441 : Int) * 4915824947532169074264961 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH5) = N3.frac (329158161237378157441) (54074074422853859816914571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54074074422853859816914571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (486666669805684738352231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54074074422853859816914571 + (329158161237378157441 : Int) * 9) * (486666669805684738352231139 : Int) = (54077036846304996220331540 : Int) * 9 * 54074074422853859816914571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH5)) = N3.frac (54077036846304996220331540) (486666669805684738352231139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486666669805684738352231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (486666669805684738352231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54077036846304996220331540 : Int) * 486666669805684738352231139 = (54077036846304996220331540 : Int) * 486666669805684738352231139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH5)) = q11EdgeS003G011082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 4 1 q11EdgeS003G011082P01LogH5 q11EdgeS003G011082P01LogH4 q11EdgeS003G011082P01LogH5_exact hBridge32
theorem q11EdgeS003G011082P01LogH3_exact : hsum (q11EdgeS003G011082P01LogY ^ 2) 3 3 = q11EdgeS003G011082P01LogH3 := by
  have hBridge1 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt2 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge6 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge8 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P01LogH3 = N3.frac (2392492755849280100252140289431847947005732166744559) (16746577095942299412486177405947534586238985605744053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P01LogH4 = N3.frac (54077036846304996220331540) (486666669805684738352231139) := rfl
  have hInt19 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (486666669805684738352231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2392368156563185630355168200849647798034140800820579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (329158161237378157441 : Int) * (54077036846304996220331540 : Int) * (2392368156563185630355168200849647798034140800820579 : Int) = (17799898013495699567441226028592710227337989140 : Int) * 4915824947532169074264961 * 486666669805684738352231139 := rfl
  have hBridge23 : ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH4) = N3.frac (17799898013495699567441226028592710227337989140) (2392368156563185630355168200849647798034140800820579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2392368156563185630355168200849647798034140800820579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16746577095942299412486177405947534586238985605744053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2392368156563185630355168200849647798034140800820579 + (17799898013495699567441226028592710227337989140 : Int) * 7) * (16746577095942299412486177405947534586238985605744053 : Int) = (2392492755849280100252140289431847947005732166744559 : Int) * 7 * 2392368156563185630355168200849647798034140800820579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH4)) = N3.frac (2392492755849280100252140289431847947005732166744559) (16746577095942299412486177405947534586238985605744053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16746577095942299412486177405947534586238985605744053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16746577095942299412486177405947534586238985605744053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2392492755849280100252140289431847947005732166744559 : Int) * 16746577095942299412486177405947534586238985605744053 = (2392492755849280100252140289431847947005732166744559 : Int) * 16746577095942299412486177405947534586238985605744053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH4)) = q11EdgeS003G011082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 3 2 q11EdgeS003G011082P01LogH4 q11EdgeS003G011082P01LogH3 q11EdgeS003G011082P01LogH4_exact hBridge32
theorem q11EdgeS003G011082P01LogH2_exact : hsum (q11EdgeS003G011082P01LogY ^ 2) 2 4 = q11EdgeS003G011082P01LogH2 := by
  have hBridge1 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt2 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge6 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge8 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P01LogH2 = N3.frac (82327179016585423837462643297112555132865949993523901476862815466054132594528) (411616207370019891773487033172580586773667499848447805291514003155502360134665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P01LogH3 = N3.frac (2392492755849280100252140289431847947005732166744559) (16746577095942299412486177405947534586238985605744053) := rfl
  have hInt19 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16746577095942299412486177405947534586238985605744053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82323241474003978354697406634516117354733499969689561058302800631100472026933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (329158161237378157441 : Int) * (2392492755849280100252140289431847947005732166744559 : Int) * (82323241474003978354697406634516117354733499969689561058302800631100472026933 : Int) = (787508516289096553047332519287555626490004766868083712002966990732113519 : Int) * 4915824947532169074264961 * 16746577095942299412486177405947534586238985605744053 := rfl
  have hBridge23 : ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH3) = N3.frac (787508516289096553047332519287555626490004766868083712002966990732113519) (82323241474003978354697406634516117354733499969689561058302800631100472026933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82323241474003978354697406634516117354733499969689561058302800631100472026933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (411616207370019891773487033172580586773667499848447805291514003155502360134665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82323241474003978354697406634516117354733499969689561058302800631100472026933 + (787508516289096553047332519287555626490004766868083712002966990732113519 : Int) * 5) * (411616207370019891773487033172580586773667499848447805291514003155502360134665 : Int) = (82327179016585423837462643297112555132865949993523901476862815466054132594528 : Int) * 5 * 82323241474003978354697406634516117354733499969689561058302800631100472026933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH3)) = N3.frac (82327179016585423837462643297112555132865949993523901476862815466054132594528) (411616207370019891773487033172580586773667499848447805291514003155502360134665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (411616207370019891773487033172580586773667499848447805291514003155502360134665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (411616207370019891773487033172580586773667499848447805291514003155502360134665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82327179016585423837462643297112555132865949993523901476862815466054132594528 : Int) * 411616207370019891773487033172580586773667499848447805291514003155502360134665 = (82327179016585423837462643297112555132865949993523901476862815466054132594528 : Int) * 411616207370019891773487033172580586773667499848447805291514003155502360134665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH3)) = q11EdgeS003G011082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 2 3 q11EdgeS003G011082P01LogH3 q11EdgeS003G011082P01LogH2 q11EdgeS003G011082P01LogH3_exact hBridge32
theorem q11EdgeS003G011082P01LogH1_exact : hsum (q11EdgeS003G011082P01LogY ^ 2) 1 5 = q11EdgeS003G011082P01LogH1 := by
  have hBridge1 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt2 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge6 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge8 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P01LogH1 = N3.frac (674504838995571113018973795152341410656507859703638362305405602570775629490875090281327476955349407203) (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P01LogH2 = N3.frac (82327179016585423837462643297112555132865949993523901476862815466054132594528) (411616207370019891773487033172580586773667499848447805291514003155502360134665) := rfl
  have hInt19 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (411616207370019891773487033172580586773667499848447805291514003155502360134665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (329158161237378157441 : Int) * (82327179016585423837462643297112555132865949993523901476862815466054132594528 : Int) * (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 : Int) = (27098662864959720672017172863791466992083274212413535470780098003260050039724522821060557399082848 : Int) * 4915824947532169074264961 * 411616207370019891773487033172580586773667499848447805291514003155502360134665 := rfl
  have hBridge23 : ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH2) = N3.frac (27098662864959720672017172863791466992083274212413535470780098003260050039724522821060557399082848) (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 + (27098662864959720672017172863791466992083274212413535470780098003260050039724522821060557399082848 : Int) * 3) * (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 : Int) = (674504838995571113018973795152341410656507859703638362305405602570775629490875090281327476955349407203 : Int) * 3 * 2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH2)) = N3.frac (674504838995571113018973795152341410656507859703638362305405602570775629490875090281327476955349407203) (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (674504838995571113018973795152341410656507859703638362305405602570775629490875090281327476955349407203 : Int) * 2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 = (674504838995571113018973795152341410656507859703638362305405602570775629490875090281327476955349407203 : Int) * 2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH2)) = q11EdgeS003G011082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 1 4 q11EdgeS003G011082P01LogH2 q11EdgeS003G011082P01LogH1 q11EdgeS003G011082P01LogH2_exact hBridge32
theorem q11EdgeS003G011082P01LogH0_exact : hsum (q11EdgeS003G011082P01LogY ^ 2) 0 6 = q11EdgeS003G011082P01LogH0 := by
  have hBridge1 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt2 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge6 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge8 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P01LogH0 = N3.frac (9947065526220473045258703440599861842431795090586369523850141944303235426181237125075297221605355850878832393035245139237722988) (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P01LogH1 = N3.frac (674504838995571113018973795152341410656507859703638362305405602570775629490875090281327476955349407203) (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065) := rfl
  have hInt19 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (329158161237378157441 : Int) * (674504838995571113018973795152341410656507859703638362305405602570775629490875090281327476955349407203 : Int) * (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 : Int) = (222018772549495990571855608487464979941767711740700166237483235269153349399242862720481554807058732794565864593199753447523 : Int) * 4915824947532169074264961 * 2023433220998118459894905333938432857568547329288277846309804467418317108322506097275519249193850973065 := rfl
  have hBridge23 : ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH1) = N3.frac (222018772549495990571855608487464979941767711740700166237483235269153349399242862720481554807058732794565864593199753447523) (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 + (222018772549495990571855608487464979941767711740700166237483235269153349399242862720481554807058732794565864593199753447523 : Int) * 1) * (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 : Int) = (9947065526220473045258703440599861842431795090586369523850141944303235426181237125075297221605355850878832393035245139237722988 : Int) * 1 * 9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH1)) = N3.frac (9947065526220473045258703440599861842431795090586369523850141944303235426181237125075297221605355850878832393035245139237722988) (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9947065526220473045258703440599861842431795090586369523850141944303235426181237125075297221605355850878832393035245139237722988 : Int) * 9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 = (9947065526220473045258703440599861842431795090586369523850141944303235426181237125075297221605355850878832393035245139237722988 : Int) * 9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P01LogY ^ 2) * q11EdgeS003G011082P01LogH1)) = q11EdgeS003G011082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 0 5 q11EdgeS003G011082P01LogH1 q11EdgeS003G011082P01LogH0 q11EdgeS003G011082P01LogH1_exact hBridge32
theorem q11EdgeS003G011082P01LogP0_exact : (q11EdgeS003G011082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P01LogP0 := by
  have hBridge1 : q11EdgeS003G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082P01LogP1_exact : (q11EdgeS003G011082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P01LogP1 := by
  have hBridge1 : q11EdgeS003G011082P01LogP1 = N3.frac (329158161237378157441) (4915824947532169074264961) := rfl
  have hBridge2 : q11EdgeS003G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt4 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge8 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge10 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (329158161237378157441 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 1 * 4915824947532169074264961 := rfl
  have hBridge15 : (q11EdgeS003G011082P01LogP0 * (q11EdgeS003G011082P01LogY ^ 2)) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (329158161237378157441 : Int) * 4915824947532169074264961 = (329158161237378157441 : Int) * 4915824947532169074264961 := rfl
  have hBridge19 : (q11EdgeS003G011082P01LogP0 * (q11EdgeS003G011082P01LogY ^ 2)) = q11EdgeS003G011082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 0 q11EdgeS003G011082P01LogP0 q11EdgeS003G011082P01LogP1 q11EdgeS003G011082P01LogP0_exact hBridge19
theorem q11EdgeS003G011082P01LogP2_exact : (q11EdgeS003G011082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P01LogP2 := by
  have hBridge1 : q11EdgeS003G011082P01LogP2 = N3.frac (108345095109171836586044441632084183668481) (24165334914779652831870385867168159576102432331521) := rfl
  have hBridge2 : q11EdgeS003G011082P01LogP1 = N3.frac (329158161237378157441) (4915824947532169074264961) := rfl
  have hBridge3 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt4 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge8 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge10 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge9.trans hBridge8
  have hInt11 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24165334914779652831870385867168159576102432331521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (329158161237378157441 : Int) * (329158161237378157441 : Int) * (24165334914779652831870385867168159576102432331521 : Int) = (108345095109171836586044441632084183668481 : Int) * 4915824947532169074264961 * 4915824947532169074264961 := rfl
  have hBridge15 : (q11EdgeS003G011082P01LogP1 * (q11EdgeS003G011082P01LogY ^ 2)) = N3.frac (108345095109171836586044441632084183668481) (24165334914779652831870385867168159576102432331521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24165334914779652831870385867168159576102432331521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24165334914779652831870385867168159576102432331521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108345095109171836586044441632084183668481 : Int) * 24165334914779652831870385867168159576102432331521 = (108345095109171836586044441632084183668481 : Int) * 24165334914779652831870385867168159576102432331521 := rfl
  have hBridge19 : (q11EdgeS003G011082P01LogP1 * (q11EdgeS003G011082P01LogY ^ 2)) = q11EdgeS003G011082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 1 q11EdgeS003G011082P01LogP1 q11EdgeS003G011082P01LogP2 q11EdgeS003G011082P01LogP1_exact hBridge19
theorem q11EdgeS003G011082P01LogP3_exact : (q11EdgeS003G011082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P01LogP3 := by
  have hBridge1 : q11EdgeS003G011082P01LogP3 = N3.frac (35662672285223855008440017980133849902667253971263643767317121) (118792556239543980309808667582274339617220057676319712926843868154546135681) := rfl
  have hBridge2 : q11EdgeS003G011082P01LogP2 = N3.frac (108345095109171836586044441632084183668481) (24165334914779652831870385867168159576102432331521) := rfl
  have hBridge3 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt4 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge8 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge10 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge9.trans hBridge8
  have hInt11 : (24165334914779652831870385867168159576102432331521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (118792556239543980309808667582274339617220057676319712926843868154546135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108345095109171836586044441632084183668481 : Int) * (329158161237378157441 : Int) * (118792556239543980309808667582274339617220057676319712926843868154546135681 : Int) = (35662672285223855008440017980133849902667253971263643767317121 : Int) * 24165334914779652831870385867168159576102432331521 * 4915824947532169074264961 := rfl
  have hBridge15 : (q11EdgeS003G011082P01LogP2 * (q11EdgeS003G011082P01LogY ^ 2)) = N3.frac (35662672285223855008440017980133849902667253971263643767317121) (118792556239543980309808667582274339617220057676319712926843868154546135681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118792556239543980309808667582274339617220057676319712926843868154546135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118792556239543980309808667582274339617220057676319712926843868154546135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35662672285223855008440017980133849902667253971263643767317121 : Int) * 118792556239543980309808667582274339617220057676319712926843868154546135681 = (35662672285223855008440017980133849902667253971263643767317121 : Int) * 118792556239543980309808667582274339617220057676319712926843868154546135681 := rfl
  have hBridge19 : (q11EdgeS003G011082P01LogP2 * (q11EdgeS003G011082P01LogY ^ 2)) = q11EdgeS003G011082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 2 q11EdgeS003G011082P01LogP2 q11EdgeS003G011082P01LogP3 q11EdgeS003G011082P01LogP2_exact hBridge19
theorem q11EdgeS003G011082P01LogP4_exact : (q11EdgeS003G011082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P01LogP4 := by
  have hBridge1 : q11EdgeS003G011082P01LogP4 = N3.frac (11738659634215491024397411309270223539705066144549897767634969172092022918912847361) (583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441) := rfl
  have hBridge2 : q11EdgeS003G011082P01LogP3 = N3.frac (35662672285223855008440017980133849902667253971263643767317121) (118792556239543980309808667582274339617220057676319712926843868154546135681) := rfl
  have hBridge3 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt4 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge8 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge10 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge9.trans hBridge8
  have hInt11 : (118792556239543980309808667582274339617220057676319712926843868154546135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35662672285223855008440017980133849902667253971263643767317121 : Int) * (329158161237378157441 : Int) * (583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441 : Int) = (11738659634215491024397411309270223539705066144549897767634969172092022918912847361 : Int) * 118792556239543980309808667582274339617220057676319712926843868154546135681 * 4915824947532169074264961 := rfl
  have hBridge15 : (q11EdgeS003G011082P01LogP3 * (q11EdgeS003G011082P01LogY ^ 2)) = N3.frac (11738659634215491024397411309270223539705066144549897767634969172092022918912847361) (583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11738659634215491024397411309270223539705066144549897767634969172092022918912847361 : Int) * 583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441 = (11738659634215491024397411309270223539705066144549897767634969172092022918912847361 : Int) * 583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441 := rfl
  have hBridge19 : (q11EdgeS003G011082P01LogP3 * (q11EdgeS003G011082P01LogY ^ 2)) = q11EdgeS003G011082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 3 q11EdgeS003G011082P01LogP3 q11EdgeS003G011082P01LogP4 q11EdgeS003G011082P01LogP3_exact hBridge19
theorem q11EdgeS003G011082P01LogP5_exact : (q11EdgeS003G011082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P01LogP5 := by
  have hBridge1 : q11EdgeS003G011082P01LogP5 = N3.frac (3863875620589805098099774338630520106313011120744778027899016268343610933109246596406337378417059363201) (2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801) := rfl
  have hBridge2 : q11EdgeS003G011082P01LogP4 = N3.frac (11738659634215491024397411309270223539705066144549897767634969172092022918912847361) (583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441) := rfl
  have hBridge3 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt4 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge8 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge10 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge9.trans hBridge8
  have hInt11 : (583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11738659634215491024397411309270223539705066144549897767634969172092022918912847361 : Int) * (329158161237378157441 : Int) * (2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801 : Int) = (3863875620589805098099774338630520106313011120744778027899016268343610933109246596406337378417059363201 : Int) * 583963411543468530994200673575305297999580758813355799800809370106296423758299017972732828050173441 * 4915824947532169074264961 := rfl
  have hBridge15 : (q11EdgeS003G011082P01LogP4 * (q11EdgeS003G011082P01LogY ^ 2)) = N3.frac (3863875620589805098099774338630520106313011120744778027899016268343610933109246596406337378417059363201) (2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3863875620589805098099774338630520106313011120744778027899016268343610933109246596406337378417059363201 : Int) * 2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801 = (3863875620589805098099774338630520106313011120744778027899016268343610933109246596406337378417059363201 : Int) * 2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801 := rfl
  have hBridge19 : (q11EdgeS003G011082P01LogP4 * (q11EdgeS003G011082P01LogY ^ 2)) = q11EdgeS003G011082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 4 q11EdgeS003G011082P01LogP4 q11EdgeS003G011082P01LogP5 q11EdgeS003G011082P01LogP4_exact hBridge19
theorem q11EdgeS003G011082P01LogP6_exact : (q11EdgeS003G011082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P01LogP6 := by
  have hBridge1 : q11EdgeS003G011082P01LogP6 = N3.frac (1271826194523273656835754651674845939549522481000986097863384668482275665037623602134674878439957290043120146239170179728641) (14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761) := rfl
  have hBridge2 : q11EdgeS003G011082P01LogP5 = N3.frac (3863875620589805098099774338630520106313011120744778027899016268343610933109246596406337378417059363201) (2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801) := rfl
  have hBridge3 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hInt4 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge8 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge10 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge9.trans hBridge8
  have hInt11 : (2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3863875620589805098099774338630520106313011120744778027899016268343610933109246596406337378417059363201 : Int) * (329158161237378157441 : Int) * (14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761 : Int) = (1271826194523273656835754651674845939549522481000986097863384668482275665037623602134674878439957290043120146239170179728641 : Int) * 2870661906911377647696430471858982504315109184090801969317144144608359674698943111749661396839985221398567915489365639100801 * 4915824947532169074264961 := rfl
  have hBridge15 : (q11EdgeS003G011082P01LogP5 * (q11EdgeS003G011082P01LogY ^ 2)) = N3.frac (1271826194523273656835754651674845939549522481000986097863384668482275665037623602134674878439957290043120146239170179728641) (14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1271826194523273656835754651674845939549522481000986097863384668482275665037623602134674878439957290043120146239170179728641 : Int) * 14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761 = (1271826194523273656835754651674845939549522481000986097863384668482275665037623602134674878439957290043120146239170179728641 : Int) * 14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761 := rfl
  have hBridge19 : (q11EdgeS003G011082P01LogP5 * (q11EdgeS003G011082P01LogY ^ 2)) = q11EdgeS003G011082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01LogY ^ 2) 5 q11EdgeS003G011082P01LogP5 q11EdgeS003G011082P01LogP6 q11EdgeS003G011082P01LogP5_exact hBridge19
def q11EdgeS003G011082P01LogPositive : QI := ⟨((192780178591 : Rat) / 137438953472), ((771120714365 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P01LogPositive_exact : logPos q11EdgeS003G011082P01LogArgument q11EdgeS003G011082P01LogK = q11EdgeS003G011082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082P01LogArgument q11EdgeS003G011082P01LogK q11EdgeS003G011082P01LogDown q11EdgeS003G011082P01LogUp q11EdgeS003G011082P01LogY q11EdgeS003G011082P01LogH0 q11EdgeS003G011082P01LogP6 q11EdgeS003G011082P01LogPositive
    q11EdgeS003G011082P01LogDown_exact q11EdgeS003G011082P01LogUp_exact q11EdgeS003G011082P01LogY_exact q11EdgeS003G011082P01LogH0_exact q11EdgeS003G011082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P01LogDown = N3.frac (1117654344255) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082P01LogUp = N3.frac (17463349129) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G011082P01LogY = N3.frac (18142716479) (2217165972031) := rfl
  have hBridge7 : q11EdgeS003G011082P01LogH0 = N3.frac (9947065526220473045258703440599861842431795090586369523850141944303235426181237125075297221605355850878832393035245139237722988) (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465) := rfl
  have hBridge8 : q11EdgeS003G011082P01LogP6 = N3.frac (1271826194523273656835754651674845939549522481000986097863384668482275665037623602134674878439957290043120146239170179728641) (14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1117654344255 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1117654344254 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2217165972031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217165972030 rfl
  have hInt15 : (0 : Int) * 2217165972031 ≤ (18142716479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18142716479 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G011082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18142716479 : Int) * (9947065526220473045258703440599861842431795090586369523850141944303235426181237125075297221605355850878832393035245139237722988 : Int) * (22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 : Int) = (180466789640252982905390391729945111093810630223532624133139353779399409539594918829710179018242404430398459089399546815452886352824719252 : Int) * 2217165972031 * 9946843507447923549268131584991374377451853322874628823683904461067966272831837882212576740050548792146037827170651939484275465 := rfl
  have hBridge21 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0) = N3.frac (180466789640252982905390391729945111093810630223532624133139353779399409539594918829710179018242404430398459089399546815452886352824719252) (22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (180466789640252982905390391729945111093810630223532624133139353779399409539594918829710179018242404430398459089399546815452886352824719252 : Int) * (22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 : Int) = (360933579280505965810780783459890222187621260447065248266278707558798819079189837659420358036484808860796918178799093630905772705649438504 : Int) * 1 * 22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) = N3.frac (360933579280505965810780783459890222187621260447065248266278707558798819079189837659420358036484808860796918178799093630905772705649438504) (22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31287917676306249215166173780447825522680806365495361643369462522196087583147574977645809166468035763878429019579237869453476384379118047746031513455655882038591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18142716479 : Int) * (1271826194523273656835754651674845939549522481000986097863384668482275665037623602134674878439957290043120146239170179728641 : Int) * (31287917676306249215166173780447825522680806365495361643369462522196087583147574977645809166468035763878429019579237869453476384379118047746031513455655882038591 : Int) = (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039 : Int) * 2217165972031 * 14111671417925219448213005488771420830974620568340180356038279001315514025986861953715847685715268809664581883849891518655388125946216269930061333761 := rfl
  have hBridge31 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) = N3.frac (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039) (31287917676306249215166173780447825522680806365495361643369462522196087583147574977645809166468035763878429019579237869453476384379118047746031513455655882038591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2217165972031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18142716479 : Int) * (18142716479 : Int) * (4915824947532169074264961 : Int) = (329158161237378157441 : Int) * 2217165972031 * 2217165972031 := rfl
  have hBridge36 : (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) = N3.frac (329158161237378157441) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G011082P01LogY ^ 2) = (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogY) := pow_two q11EdgeS003G011082P01LogY
  have hBridge38 : (q11EdgeS003G011082P01LogY ^ 2) = N3.frac (329158161237378157441) (4915824947532169074264961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4915824947532169074264961 - (329158161237378157441 : Int) * 1) * (4915824947532169074264961 : Int) = (4915495789370931696107520 : Int) * 1 * 4915824947532169074264961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2)) = N3.frac (4915495789370931696107520) (4915824947532169074264961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (31287917676306249215166173780447825522680806365495361643369462522196087583147574977645809166468035763878429019579237869453476384379118047746031513455655882038591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4915824947532169074264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31285822672199878514875903563200548144630539013333389304925993286550370946242440622516276552653404602756823649130610771730163219331598035506267100784691899269120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4915495789370931696107520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039 : Int) * 4915824947532169074264961 * (31285822672199878514875903563200548144630539013333389304925993286550370946242440622516276552653404602756823649130610771730163219331598035506267100784691899269120 : Int) = (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039 : Int) * 31287917676306249215166173780447825522680806365495361643369462522196087583147574977645809166468035763878429019579237869453476384379118047746031513455655882038591 * (4915495789370931696107520 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))) = N3.frac (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039) (31285822672199878514875903563200548144630539013333389304925993286550370946242440622516276552653404602756823649130610771730163219331598035506267100784691899269120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (31285822672199878514875903563200548144630539013333389304925993286550370946242440622516276552653404602756823649130610771730163219331598035506267100784691899269120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15642911336099939257437951781600274072315269506666694652462996643275185473121220311258138276326702301378411824565305385865081609665799017753133550392345949634560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039 : Int) * (15642911336099939257437951781600274072315269506666694652462996643275185473121220311258138276326702301378411824565305385865081609665799017753133550392345949634560 : Int) = (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039 : Int) * 1 * 31285822672199878514875903563200548144630539013333389304925993286550370946242440622516276552653404602756823649130610771730163219331598035506267100784691899269120 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2)))) = N3.frac (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039) (15642911336099939257437951781600274072315269506666694652462996643275185473121220311258138276326702301378411824565305385865081609665799017753133550392345949634560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G011082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G011082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G011082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G011082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((17463349129 : Int) * 1099511627776 - (1117654344255 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G011082P01LogUp - q11EdgeS003G011082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1117654344255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1117654344255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1117654344255 : Int) = (1 : Int) * 1099511627776 * (1117654344255 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G011082P01LogUp - q11EdgeS003G011082P01LogDown) / q11EdgeS003G011082P01LogDown) = N3.frac (1) (1117654344255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15642911336099939257437951781600274072315269506666694652462996643275185473121220311258138276326702301378411824565305385865081609665799017753133550392345949634560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3613512518639085968468166861549663310704827256040006464718952224596567844291001891900629941831468231618413131474585544134833851832799573100973850140631914365583360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((360933579280505965810780783459890222187621260447065248266278707558798819079189837659420358036484808860796918178799093630905772705649438504 : Int) * 15642911336099939257437951781600274072315269506666694652462996643275185473121220311258138276326702301378411824565305385865081609665799017753133550392345949634560 - (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039 : Int) * 22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415) * (3613512518639085968468166861549663310704827256040006464718952224596567844291001891900629941831468231618413131474585544134833851832799573100973850140631914365583360 : Int) = (59138916306530214315898228935809816984659331596016208099101861067968600913357954956080099029716412429324261232724916439571099616492850563341980888632486497164327 : Int) * 22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 * 15642911336099939257437951781600274072315269506666694652462996643275185473121220311258138276326702301378411824565305385865081609665799017753133550392345949634560 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))))) = N3.frac (59138916306530214315898228935809816984659331596016208099101861067968600913357954956080099029716412429324261232724916439571099616492850563341980888632486497164327) (3613512518639085968468166861549663310704827256040006464718952224596567844291001891900629941831468231618413131474585544134833851832799573100973850140631914365583360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G011082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3613512518639085968468166861549663310704827256040006464718952224596567844291001891900629941831468231618413131474585544134833851832799573100973850140631914365583360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (344611408103855702254120527415243464537127233127594610664267752132088455609417142095625871832987616693345368525942377484782586272506673154923806203902427136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((59138916306530214315898228935809816984659331596016208099101861067968600913357954956080099029716412429324261232724916439571099616492850563341980888632486497164327 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3613512518639085968468166861549663310704827256040006464718952224596567844291001891900629941831468231618413131474585544134833851832799573100973850140631914365583360) * (344611408103855702254120527415243464537127233127594610664267752132088455609417142095625871832987616693345368525942377484782586272506673154923806203902427136000000000000000000000 : Int) = (483372778390124200689467213951964428150569250742733699510596973340140521383558597143437245420100224536245006445678488423096442786618067095607330214006075059911667784169468263799 : Int) * 3613512518639085968468166861549663310704827256040006464718952224596567844291001891900629941831468231618413131474585544134833851832799573100973850140631914365583360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))))) + ((q11EdgeS003G011082P01LogK : Rat) * L2.lo)) = N3.frac (483372778390124200689467213951964428150569250742733699510596973340140521383558597143437245420100224536245006445678488423096442786618067095607330214006075059911667784169468263799) (344611408103855702254120527415243464537127233127594610664267752132088455609417142095625871832987616693345368525942377484782586272506673154923806203902427136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15642911336099939257437951781600274072315269506666694652462996643275185473121220311258138276326702301378411824565305385865081609665799017753133550392345949634560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (722702503727817193693633372309932662140965451208001292943790444919313568858200378380125988366293646323682626294917108826966770366559914620194770028126382873116672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((360933579280505965810780783459890222187621260447065248266278707558798819079189837659420358036484808860796918178799093630905772705649438504 : Int) * 15642911336099939257437951781600274072315269506666694652462996643275185473121220311258138276326702301378411824565305385865081609665799017753133550392345949634560 + (23074382057801256522900636915342132377251359352637554892955935715589334627498777881448105494379934938121498497750282695048206818975039 : Int) * 22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415) * (722702503727817193693633372309932662140965451208001292943790444919313568858200378380125988366293646323682626294917108826966770366559914620194770028126382873116672 : Int) = (11827783261306042863179647919234865537767969035222092597433403871619324366381663100344479926397802066751928492349930968620208205725031304794517200180807372726469 : Int) * 22053802953831016804225652484288613262333665861513763703011454148713094637659525985120056192827356220813462937584113689922629000196489519415 * 15642911336099939257437951781600274072315269506666694652462996643275185473121220311258138276326702301378411824565305385865081609665799017753133550392345949634560 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))))) = N3.frac (11827783261306042863179647919234865537767969035222092597433403871619324366381663100344479926397802066751928492349930968620208205725031304794517200180807372726469) (722702503727817193693633372309932662140965451208001292943790444919313568858200378380125988366293646323682626294917108826966770366559914620194770028126382873116672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (722702503727817193693633372309932662140965451208001292943790444919313568858200378380125988366293646323682626294917108826966770366559914620194770028126382873116672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1117654344255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (45740664792899822385672998247464092540567433620759575502771547146791998029000023948109239770018585210359659892083361318162453820668349026594605697982682460323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11827783261306042863179647919234865537767969035222092597433403871619324366381663100344479926397802066751928492349930968620208205725031304794517200180807372726469 : Int) * 1117654344255 + (1 : Int) * 722702503727817193693633372309932662140965451208001292943790444919313568858200378380125988366293646323682626294917108826966770366559914620194770028126382873116672) * (45740664792899822385672998247464092540567433620759575502771547146791998029000023948109239770018585210359659892083361318162453820668349026594605697982682460323840 : Int) = (748593877338776405322623958199086606488632422370090638082009999841773861811876268900552505597788186400940952299091344554626773412343880960840136071077109000023 : Int) * 722702503727817193693633372309932662140965451208001292943790444919313568858200378380125988366293646323682626294917108826966770366559914620194770028126382873116672 * 1117654344255 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))))) + ((q11EdgeS003G011082P01LogUp - q11EdgeS003G011082P01LogDown) / q11EdgeS003G011082P01LogDown)) = N3.frac (748593877338776405322623958199086606488632422370090638082009999841773861811876268900552505597788186400940952299091344554626773412343880960840136071077109000023) (45740664792899822385672998247464092540567433620759575502771547146791998029000023948109239770018585210359659892083361318162453820668349026594605697982682460323840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G011082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (45740664792899822385672998247464092540567433620759575502771547146791998029000023948109239770018585210359659892083361318162453820668349026594605697982682460323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4362169722833616484229373764749917272621863710475881147648958887747955134296419520197795845987185021434751500328384525123830205981097128543339319036739584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((748593877338776405322623958199086606488632422370090638082009999841773861811876268900552505597788186400940952299091344554626773412343880960840136071077109000023 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 45740664792899822385672998247464092540567433620759575502771547146791998029000023948109239770018585210359659892083361318162453820668349026594605697982682460323840) * (4362169722833616484229373764749917272621863710475881147648958887747955134296419520197795845987185021434751500328384525123830205981097128543339319036739584000000000000000000000 : Int) = (6118642764435854875991198168124605394905418673844213842936436016472349795331932708063035331360733646095043825403532080120194106355787531151674459468822896788704313549589938599 : Int) * 45740664792899822385672998247464092540567433620759575502771547146791998029000023948109239770018585210359659892083361318162453820668349026594605697982682460323840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))))) + ((q11EdgeS003G011082P01LogUp - q11EdgeS003G011082P01LogDown) / q11EdgeS003G011082P01LogDown)) + ((q11EdgeS003G011082P01LogK : Rat) * L2.hi)) = N3.frac (6118642764435854875991198168124605394905418673844213842936436016472349795331932708063035331360733646095043825403532080120194106355787531151674459468822896788704313549589938599) (4362169722833616484229373764749917272621863710475881147648958887747955134296419520197795845987185021434751500328384525123830205981097128543339319036739584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (344611408103855702254120527415243464537127233127594610664267752132088455609417142095625871832987616693345368525942377484782586272506673154923806203902427136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1542241428728 : Int) * 344611408103855702254120527415243464537127233127594610664267752132088455609417142095625871832987616693345368525942377484782586272506673154923806203902427136000000000000000000000 ≤ (483372778390124200689467213951964428150569250742733699510596973340140521383558597143437245420100224536245006445678488423096442786618067095607330214006075059911667784169468263799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274881012942385584510092594977688885736782680133729532587712433471349631767072892492564659033257542448511342093746271184072829938186095033096707744757405139111094970011063681024 rfl
  have hInt114 : (483372778390124200689467213951964428150569250742733699510596973340140521383558597143437245420100224536245006445678488423096442786618067095607330214006075059911667784169468263799 : Int) * 1099511627776 < ((1542241428728 : Int)+1) * 344611408103855702254120527415243464537127233127594610664267752132088455609417142095625871832987616693345368525942377484782586272506673154923806203902427136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69730395161470117744027932437554578800344552993865078076555318660738823842344249603061212799730074244834026432196106300709756334320578121827098459145021996888905029988936318975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))))) + ((q11EdgeS003G011082P01LogK : Rat) * L2.lo))) = N3.frac (1542241428728) 1099511627776 := root129_rdn_cert (1542241428728 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4362169722833616484229373764749917272621863710475881147648958887747955134296419520197795845987185021434751500328384525123830205981097128543339319036739584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1542241428730 : Int)-1) * 4362169722833616484229373764749917272621863710475881147648958887747955134296419520197795845987185021434751500328384525123830205981097128543339319036739584000000000000000000000 < (6118642764435854875991198168124605394905418673844213842936436016472349795331932708063035331360733646095043825403532080120194106355787531151674459468822896788704313549589938599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3408696051233627786412243037230099034198652240746609781797413195572669055470439007902323385133499157971434773319779091240019083382894890747195500738814184862325886298382925823 rfl
  have hInt118 : (6118642764435854875991198168124605394905418673844213842936436016472349795331932708063035331360733646095043825403532080120194106355787531151674459468822896788704313549589938599 : Int) * 1099511627776 ≤ (1542241428730 : Int) * 4362169722833616484229373764749917272621863710475881147648958887747955134296419520197795845987185021434751500328384525123830205981097128543339319036739584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953473671599988697817130727519818238423211469729271365851545692175286078825980512295472460853685863463316727008605433883811122598202237796143818297925399137674113701617074176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))))) + ((q11EdgeS003G011082P01LogUp - q11EdgeS003G011082P01LogDown) / q11EdgeS003G011082P01LogDown)) + ((q11EdgeS003G011082P01LogK : Rat) * L2.hi))) = N3.frac (1542241428730) 1099511627776 := root129_rup_cert (1542241428730 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G011082P01LogPositive.lo = N3.frac (192780178591) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G011082P01LogPositive.hi = N3.frac (771120714365) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1542241428728 : Int) * 137438953472 = (192780178591 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))))) + ((q11EdgeS003G011082P01LogK : Rat) * L2.lo))) = q11EdgeS003G011082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1542241428730 : Int) * 549755813888 = (771120714365 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P01LogY * q11EdgeS003G011082P01LogP6) / ((1 : Rat) - (q11EdgeS003G011082P01LogY ^ 2))))) + ((q11EdgeS003G011082P01LogUp - q11EdgeS003G011082P01LogDown) / q11EdgeS003G011082P01LogDown)) + ((q11EdgeS003G011082P01LogK : Rat) * L2.hi))) = q11EdgeS003G011082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G011082P01LogValue : QI := ⟨((192780178591 : Rat) / 137438953472), ((771120714365 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P01LogValue_exact : logI q11EdgeS003G011082P01LogArgument = q11EdgeS003G011082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082P01LogArgument q11EdgeS003G011082P01LogK q11EdgeS003G011082P01LogPositive q11EdgeS003G011082P01LogValue q11EdgeS003G011082P01LogK_exact q11EdgeS003G011082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P01LogArgument = N3.frac (397092208283476248012178165009165804049) (97661567404735522966513255564506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97661567404735522966513255564506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97661567404735522966513255564506249999 rfl
  have hInt7 : (0 : Int) * 97661567404735522966513255564506250000 < (397092208283476248012178165009165804049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397092208283476248012178165009165804048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P01LogPositive.lo = N3.frac (192780178591) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G011082P01LogPositive.hi = N3.frac (771120714365) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G011082P01LogValue.lo = N3.frac (192780178591) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G011082P01LogValue.hi = N3.frac (771120714365) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (192780178591 : Int) * 137438953472 = (192780178591 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G011082P01LogPositive.lo = q11EdgeS003G011082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (771120714365 : Int) * 549755813888 = (771120714365 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G011082P01LogPositive.hi = q11EdgeS003G011082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082P01AtanMagnitude : Rat := ((19776567366437982743 : Rat) / 2445320323437500000)
def q11EdgeS003G011082P01AtanReduced : Rat := ((2445320323437500000 : Rat) / 19776567366437982743)
def q11EdgeS003G011082P01AtanRatio : Rat := ((2445320323437500000 : Rat) / 19776567366437982743)
def q11EdgeS003G011082P01AtanDown : Rat := ((8496981805 : Rat) / 68719476736)
def q11EdgeS003G011082P01AtanUp : Rat := ((135951708881 : Rat) / 1099511627776)
def q11EdgeS003G011082P01AtanIndex : Nat := 0
theorem q11EdgeS003G011082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082P01AtanArgument = q11EdgeS003G011082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082P01AtanArgument = N3.frac (19776567366437982743) (2445320323437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2445320323437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2445320323437499999 rfl
  have hInt5 : (0 : Int) * 2445320323437500000 ≤ (19776567366437982743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19776567366437982743 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082P01AtanMagnitude = N3.frac (19776567366437982743) (2445320323437500000) := rfl
  have hInt8 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19776567366437982743 : Int) * 2445320323437500000 = (19776567366437982743 : Int) * 2445320323437500000 := rfl
  have hBridge11 : q11EdgeS003G011082P01AtanArgument = q11EdgeS003G011082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082P01AtanMagnitude = q11EdgeS003G011082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G011082P01AtanMagnitude = N3.frac (19776567366437982743) (2445320323437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2445320323437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2445320323437499999 rfl
  have hInt5 : (1 : Int) * 2445320323437500000 < (19776567366437982743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17331247043000482742 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2445320323437500000 * (19776567366437982743 : Int) = (2445320323437500000 : Int) * 1 * (19776567366437982743 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082P01AtanMagnitude) = N3.frac (2445320323437500000) (19776567366437982743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082P01AtanReduced = N3.frac (2445320323437500000) (19776567366437982743) := rfl
  have hInt14 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2445320323437500000 : Int) * 19776567366437982743 = (2445320323437500000 : Int) * 19776567366437982743 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082P01AtanMagnitude) = q11EdgeS003G011082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082P01AtanIndex_exact : atIdx q11EdgeS003G011082P01AtanReduced = q11EdgeS003G011082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G011082P01AtanReduced = N3.frac (2445320323437500000) (19776567366437982743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19776567366437982743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19776567366437982742 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2445320323437500000 : Int) * 8 < (1 : Int) * 19776567366437982743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214004778937982742 rfl
  have hBridge13 : q11EdgeS003G011082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G011082P01AtanIndex]
theorem q11EdgeS003G011082P01AtanRatio_exact : (q11EdgeS003G011082P01AtanReduced - (q11EdgeS003G011082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082P01AtanReduced * ((q11EdgeS003G011082P01AtanIndex : Rat) / 4)) = q11EdgeS003G011082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G011082P01AtanReduced = N3.frac (2445320323437500000) (19776567366437982743) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G011082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G011082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G011082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2445320323437500000 : Int) * 1 - (0 : Int) * 19776567366437982743) * (19776567366437982743 : Int) = (2445320323437500000 : Int) * 19776567366437982743 * 1 := rfl
  have hBridge16 : (q11EdgeS003G011082P01AtanReduced - ((q11EdgeS003G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2445320323437500000) (19776567366437982743) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2445320323437500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19776567366437982743 * 1 := rfl
  have hBridge22 : (q11EdgeS003G011082P01AtanReduced * ((q11EdgeS003G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082P01AtanReduced * ((q11EdgeS003G011082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2445320323437500000 : Int) * 1 * (19776567366437982743 : Int) = (2445320323437500000 : Int) * 19776567366437982743 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082P01AtanReduced - ((q11EdgeS003G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P01AtanReduced * ((q11EdgeS003G011082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2445320323437500000) (19776567366437982743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082P01AtanRatio = N3.frac (2445320323437500000) (19776567366437982743) := rfl
  have hInt35 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19776567366437982743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2445320323437500000 : Int) * 19776567366437982743 = (2445320323437500000 : Int) * 19776567366437982743 := rfl
  have hBridge38 : ((q11EdgeS003G011082P01AtanReduced - ((q11EdgeS003G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P01AtanReduced * ((q11EdgeS003G011082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082P01AtanDown_exact : rdn q11EdgeS003G011082P01AtanRatio = q11EdgeS003G011082P01AtanDown := by
  have hBridge1 : q11EdgeS003G011082P01AtanRatio = N3.frac (2445320323437500000) (19776567366437982743) := rfl
  have hInt2 : 0 < (19776567366437982743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135951708880 : Int) * 19776567366437982743 ≤ (2445320323437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8815516349200142160 rfl
  have hInt4 : (2445320323437500000 : Int) * 1099511627776 < ((135951708880 : Int)+1) * 19776567366437982743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10961051017237840582 rfl
  have hBridge5 : (rdn q11EdgeS003G011082P01AtanRatio) = N3.frac (135951708880) 1099511627776 := root129_rdn_cert (135951708880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135951708880 : Int) * 68719476736 = (8496981805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082P01AtanRatio) = q11EdgeS003G011082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082P01AtanUp_exact : rup q11EdgeS003G011082P01AtanRatio = q11EdgeS003G011082P01AtanUp := by
  have hBridge1 : q11EdgeS003G011082P01AtanRatio = N3.frac (2445320323437500000) (19776567366437982743) := rfl
  have hInt2 : 0 < (19776567366437982743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135951708881 : Int)-1) * 19776567366437982743 < (2445320323437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8815516349200142159 rfl
  have hInt4 : (2445320323437500000 : Int) * 1099511627776 ≤ (135951708881 : Int) * 19776567366437982743 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10961051017237840583 rfl
  have hBridge5 : (rup q11EdgeS003G011082P01AtanRatio) = N3.frac (135951708881) 1099511627776 := root129_rup_cert (135951708881 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P01AtanUp = N3.frac (135951708881) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135951708881 : Int) * 1099511627776 = (135951708881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082P01AtanRatio) = q11EdgeS003G011082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082P01AtanH0 : Rat := ((1619320967049513752506491795684246538465715744890837738195856428218811193685160693858684463878244230110025563593 : Rat) / (693 * 2 ^ 360))
def q11EdgeS003G011082P01AtanH1 : Rat := ((113839208131815548580212240107534488414268665468810912821589239130070365512643399144426271 : Rat) / (693 * 2 ^ 288))
def q11EdgeS003G011082P01AtanH2 : Rat := ((72193784778141090871222755440392077173526308163640818231432019852573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G011082P01AtanH3 : Rat := ((2181849120305152140671242043522294597362099759 : Rat) / (693 * 2 ^ 144))
def q11EdgeS003G011082P01AtanH4 : Rat := ((51296243013415587828431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G011082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P01AtanP1 : Rat := ((72198699794501058025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G011082P01AtanP2 : Rat := ((5212652252016487118288950152844416900625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G011082P01AtanP3 : Rat := ((376346715076468225834219262335572273740111977635753783765625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G011082P01AtanP4 : Rat := ((27171743500452554732556044626949861759955152979992409185786965192061131125390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G011082P01AtanP5 : Rat := ((1961764551882359322410311167981718726019393940413282592244168932601571433068025001397985503916015625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G011082P01AtanP6 : Rat := ((141636849948848356195020497501664863933486722946686107807003312571359018911860402950569070011447320353559069804931640625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G011082P01AtanH6_exact : hsum (-q11EdgeS003G011082P01AtanDown ^ 2) 6 0 = q11EdgeS003G011082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge8 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (-72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082P01AtanH5_exact : hsum (-q11EdgeS003G011082P01AtanDown ^ 2) 5 1 = q11EdgeS003G011082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge8 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (-72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-72198699794501058025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH6)) = q11EdgeS003G011082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P01AtanDown ^ 2) 5 0 q11EdgeS003G011082P01AtanH6 q11EdgeS003G011082P01AtanH5 q11EdgeS003G011082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1dac4ba970a2b3d7 : q11EdgeS003G011082P01AtanH4 = N3.frac (51296243013415587828431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanH4_exact : hsum (-q11EdgeS003G011082P01AtanDown ^ 2) 4 2 = q11EdgeS003G011082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge8 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (-72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P01AtanH4 = N3.frac (51296243013415587828431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1dac4ba970a2b3d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-72198699794501058025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-72198699794501058025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH5) = N3.frac (-72198699794501058025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-72198699794501058025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51296243013415587828431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH5)) = N3.frac (51296243013415587828431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51296243013415587828431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51296243013415587828431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH5)) = q11EdgeS003G011082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P01AtanDown ^ 2) 4 1 q11EdgeS003G011082P01AtanH5 q11EdgeS003G011082P01AtanH4 q11EdgeS003G011082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a5ee2b3bc4e390af : q11EdgeS003G011082P01AtanH3 = N3.frac (2181849120305152140671242043522294597362099759) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanH3_exact : hsum (-q11EdgeS003G011082P01AtanDown ^ 2) 3 3 = q11EdgeS003G011082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge8 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (-72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P01AtanH3 = N3.frac (2181849120305152140671242043522294597362099759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a5ee2b3bc4e390af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P01AtanH4 = N3.frac (51296243013415587828431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1dac4ba970a2b3d7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-72198699794501058025 : Int) * (51296243013415587828431 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-3703522049911364334399152209984741675708775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH4) = N3.frac (-3703522049911364334399152209984741675708775) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-3703522049911364334399152209984741675708775 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2181849120305152140671242043522294597362099759 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH4)) = N3.frac (2181849120305152140671242043522294597362099759) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2181849120305152140671242043522294597362099759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2181849120305152140671242043522294597362099759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH4)) = q11EdgeS003G011082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P01AtanDown ^ 2) 3 2 q11EdgeS003G011082P01AtanH4 q11EdgeS003G011082P01AtanH3 q11EdgeS003G011082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d4f9fdab0cff3496 : q11EdgeS003G011082P01AtanH2 = N3.frac (72193784778141090871222755440392077173526308163640818231432019852573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanH2_exact : hsum (-q11EdgeS003G011082P01AtanDown ^ 2) 2 4 = q11EdgeS003G011082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge8 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (-72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P01AtanH2 = N3.frac (72193784778141090871222755440392077173526308163640818231432019852573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d4f9fdab0cff3496
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P01AtanH3 = N3.frac (2181849120305152140671242043522294597362099759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a5ee2b3bc4e390af
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-72198699794501058025 : Int) * (2181849120305152140671242043522294597362099759 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-157526669633807902086887548878306484693598589787943173561097515975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH3) = N3.frac (-157526669633807902086887548878306484693598589787943173561097515975) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-157526669633807902086887548878306484693598589787943173561097515975 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72193784778141090871222755440392077173526308163640818231432019852573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH3)) = N3.frac (72193784778141090871222755440392077173526308163640818231432019852573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72193784778141090871222755440392077173526308163640818231432019852573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72193784778141090871222755440392077173526308163640818231432019852573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH3)) = q11EdgeS003G011082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P01AtanDown ^ 2) 2 3 q11EdgeS003G011082P01AtanH3 q11EdgeS003G011082P01AtanH2 q11EdgeS003G011082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_702fc8b10b21cda3 : q11EdgeS003G011082P01AtanH1 = N3.frac (113839208131815548580212240107534488414268665468810912821589239130070365512643399144426271) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanH1_exact : hsum (-q11EdgeS003G011082P01AtanDown ^ 2) 1 5 = q11EdgeS003G011082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge8 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (-72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P01AtanH1 = N3.frac (113839208131815548580212240107534488414268665468810912821589239130070365512643399144426271) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_702fc8b10b21cda3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P01AtanH2 = N3.frac (72193784778141090871222755440392077173526308163640818231432019852573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d4f9fdab0cff3496
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-72198699794501058025 : Int) * (72193784778141090871222755440392077173526308163640818231432019852573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-1042459478845165757681059214381125648936705365376409907157939532249478297251810603709665 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH2) = N3.frac (-1042459478845165757681059214381125648936705365376409907157939532249478297251810603709665) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-1042459478845165757681059214381125648936705365376409907157939532249478297251810603709665 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (113839208131815548580212240107534488414268665468810912821589239130070365512643399144426271 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH2)) = N3.frac (113839208131815548580212240107534488414268665468810912821589239130070365512643399144426271) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (113839208131815548580212240107534488414268665468810912821589239130070365512643399144426271 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (113839208131815548580212240107534488414268665468810912821589239130070365512643399144426271 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH2)) = q11EdgeS003G011082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P01AtanDown ^ 2) 1 4 q11EdgeS003G011082P01AtanH2 q11EdgeS003G011082P01AtanH1 q11EdgeS003G011082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e0de049a843e06c : q11EdgeS003G011082P01AtanH0 = N3.frac (1619320967049513752506491795684246538465715744890837738195856428218811193685160693858684463878244230110025563593) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanH0_exact : hsum (-q11EdgeS003G011082P01AtanDown ^ 2) 0 6 = q11EdgeS003G011082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge8 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (-72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P01AtanH0 = N3.frac (1619320967049513752506491795684246538465715744890837738195856428218811193685160693858684463878244230110025563593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9e0de049a843e06c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P01AtanH1 = N3.frac (113839208131815548580212240107534488414268665468810912821589239130070365512643399144426271) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_702fc8b10b21cda3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-72198699794501058025 : Int) * (113839208131815548580212240107534488414268665468810912821589239130070365512643399144426271 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-8219042812752674420918257890764021505632261502627932204296215053009660719262957461658942002400481091105374775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH1) = N3.frac (-8219042812752674420918257890764021505632261502627932204296215053009660719262957461658942002400481091105374775) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-8219042812752674420918257890764021505632261502627932204296215053009660719262957461658942002400481091105374775 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1619320967049513752506491795684246538465715744890837738195856428218811193685160693858684463878244230110025563593 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH1)) = N3.frac (1619320967049513752506491795684246538465715744890837738195856428218811193685160693858684463878244230110025563593) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1619320967049513752506491795684246538465715744890837738195856428218811193685160693858684463878244230110025563593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1619320967049513752506491795684246538465715744890837738195856428218811193685160693858684463878244230110025563593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P01AtanDown ^ 2)) * q11EdgeS003G011082P01AtanH1)) = q11EdgeS003G011082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P01AtanDown ^ 2) 0 5 q11EdgeS003G011082P01AtanH1 q11EdgeS003G011082P01AtanH0 q11EdgeS003G011082P01AtanH1_exact hBridge33
theorem q11EdgeS003G011082P01AtanP0_exact : (q11EdgeS003G011082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e6daccaee96d73d : q11EdgeS003G011082P01AtanP1 = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanP1_exact : (q11EdgeS003G011082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G011082P01AtanP1 = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0e6daccaee96d73d
  have hBridge2 : q11EdgeS003G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge10 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (72198699794501058025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P01AtanP0 * (q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72198699794501058025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (72198699794501058025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P01AtanP0 * (q11EdgeS003G011082P01AtanDown ^ 2)) = q11EdgeS003G011082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01AtanDown ^ 2) 0 q11EdgeS003G011082P01AtanP0 q11EdgeS003G011082P01AtanP1 q11EdgeS003G011082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_90f502c5cc2f53a7 : q11EdgeS003G011082P01AtanP2 = N3.frac (5212652252016487118288950152844416900625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanP2_exact : (q11EdgeS003G011082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G011082P01AtanP2 = N3.frac (5212652252016487118288950152844416900625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_90f502c5cc2f53a7
  have hBridge2 : q11EdgeS003G011082P01AtanP1 = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0e6daccaee96d73d
  have hBridge3 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge10 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72198699794501058025 : Int) * (72198699794501058025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (5212652252016487118288950152844416900625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P01AtanP1 * (q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (5212652252016487118288950152844416900625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5212652252016487118288950152844416900625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (5212652252016487118288950152844416900625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P01AtanP1 * (q11EdgeS003G011082P01AtanDown ^ 2)) = q11EdgeS003G011082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01AtanDown ^ 2) 1 q11EdgeS003G011082P01AtanP1 q11EdgeS003G011082P01AtanP2 q11EdgeS003G011082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab7f6ab3469a317c : q11EdgeS003G011082P01AtanP3 = N3.frac (376346715076468225834219262335572273740111977635753783765625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanP3_exact : (q11EdgeS003G011082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G011082P01AtanP3 = N3.frac (376346715076468225834219262335572273740111977635753783765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ab7f6ab3469a317c
  have hBridge2 : q11EdgeS003G011082P01AtanP2 = N3.frac (5212652252016487118288950152844416900625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_90f502c5cc2f53a7
  have hBridge3 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge10 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5212652252016487118288950152844416900625 : Int) * (72198699794501058025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (376346715076468225834219262335572273740111977635753783765625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P01AtanP2 * (q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (376346715076468225834219262335572273740111977635753783765625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (376346715076468225834219262335572273740111977635753783765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (376346715076468225834219262335572273740111977635753783765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P01AtanP2 * (q11EdgeS003G011082P01AtanDown ^ 2)) = q11EdgeS003G011082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01AtanDown ^ 2) 2 q11EdgeS003G011082P01AtanP2 q11EdgeS003G011082P01AtanP3 q11EdgeS003G011082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0be1d6055f811de7 : q11EdgeS003G011082P01AtanP4 = N3.frac (27171743500452554732556044626949861759955152979992409185786965192061131125390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanP4_exact : (q11EdgeS003G011082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G011082P01AtanP4 = N3.frac (27171743500452554732556044626949861759955152979992409185786965192061131125390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0be1d6055f811de7
  have hBridge2 : q11EdgeS003G011082P01AtanP3 = N3.frac (376346715076468225834219262335572273740111977635753783765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ab7f6ab3469a317c
  have hBridge3 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge10 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (376346715076468225834219262335572273740111977635753783765625 : Int) * (72198699794501058025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (27171743500452554732556044626949861759955152979992409185786965192061131125390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P01AtanP3 * (q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (27171743500452554732556044626949861759955152979992409185786965192061131125390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27171743500452554732556044626949861759955152979992409185786965192061131125390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (27171743500452554732556044626949861759955152979992409185786965192061131125390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P01AtanP3 * (q11EdgeS003G011082P01AtanDown ^ 2)) = q11EdgeS003G011082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01AtanDown ^ 2) 3 q11EdgeS003G011082P01AtanP3 q11EdgeS003G011082P01AtanP4 q11EdgeS003G011082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2b69be377a0f9e59 : q11EdgeS003G011082P01AtanP5 = N3.frac (1961764551882359322410311167981718726019393940413282592244168932601571433068025001397985503916015625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanP5_exact : (q11EdgeS003G011082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G011082P01AtanP5 = N3.frac (1961764551882359322410311167981718726019393940413282592244168932601571433068025001397985503916015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2b69be377a0f9e59
  have hBridge2 : q11EdgeS003G011082P01AtanP4 = N3.frac (27171743500452554732556044626949861759955152979992409185786965192061131125390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0be1d6055f811de7
  have hBridge3 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge10 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27171743500452554732556044626949861759955152979992409185786965192061131125390625 : Int) * (72198699794501058025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1961764551882359322410311167981718726019393940413282592244168932601571433068025001397985503916015625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P01AtanP4 * (q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (1961764551882359322410311167981718726019393940413282592244168932601571433068025001397985503916015625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1961764551882359322410311167981718726019393940413282592244168932601571433068025001397985503916015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1961764551882359322410311167981718726019393940413282592244168932601571433068025001397985503916015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P01AtanP4 * (q11EdgeS003G011082P01AtanDown ^ 2)) = q11EdgeS003G011082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01AtanDown ^ 2) 4 q11EdgeS003G011082P01AtanP4 q11EdgeS003G011082P01AtanP5 q11EdgeS003G011082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d8b3d383b2ac071a : q11EdgeS003G011082P01AtanP6 = N3.frac (141636849948848356195020497501664863933486722946686107807003312571359018911860402950569070011447320353559069804931640625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanP6_exact : (q11EdgeS003G011082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G011082P01AtanP6 = N3.frac (141636849948848356195020497501664863933486722946686107807003312571359018911860402950569070011447320353559069804931640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d8b3d383b2ac071a
  have hBridge2 : q11EdgeS003G011082P01AtanP5 = N3.frac (1961764551882359322410311167981718726019393940413282592244168932601571433068025001397985503916015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2b69be377a0f9e59
  have hBridge3 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8496981805 : Int) * (8496981805 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (72198699794501058025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P01AtanDown ^ 2) = (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanDown) := pow_two q11EdgeS003G011082P01AtanDown
  have hBridge10 : (q11EdgeS003G011082P01AtanDown ^ 2) = N3.frac (72198699794501058025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1961764551882359322410311167981718726019393940413282592244168932601571433068025001397985503916015625 : Int) * (72198699794501058025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (141636849948848356195020497501664863933486722946686107807003312571359018911860402950569070011447320353559069804931640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P01AtanP5 * (q11EdgeS003G011082P01AtanDown ^ 2)) = N3.frac (141636849948848356195020497501664863933486722946686107807003312571359018911860402950569070011447320353559069804931640625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141636849948848356195020497501664863933486722946686107807003312571359018911860402950569070011447320353559069804931640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (141636849948848356195020497501664863933486722946686107807003312571359018911860402950569070011447320353559069804931640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P01AtanP5 * (q11EdgeS003G011082P01AtanDown ^ 2)) = q11EdgeS003G011082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P01AtanDown ^ 2) 5 q11EdgeS003G011082P01AtanP5 q11EdgeS003G011082P01AtanP6 q11EdgeS003G011082P01AtanP5_exact hBridge19
def q11EdgeS003G011082P01AtanSeries : QI := ⟨((64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Rat) / (693 * 2 ^ 468)), ((64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Rat) / (693 * 2 ^ 468))⟩
def q11EdgeS003G011082P01AtanShifted : QI := ⟨((64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Rat) / (693 * 2 ^ 468)), ((64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Rat) / (693 * 2 ^ 468))⟩
def q11EdgeS003G011082P01AtanPositive : QI := ⟨((72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059 : Rat) / (66089630126953125 * 2 ^ 468)), ((72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613 : Rat) / (66089630126953125 * 2 ^ 468))⟩
def q11EdgeS003G011082P01AtanValue : QI := ⟨((1591843670567 : Rat) / 1099511627776), ((1591843670569 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ee2a31d8cb370a36 : q11EdgeS003G011082P01AtanSeries.lo = N3.frac (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5711c0154277670 : q11EdgeS003G011082P01AtanSeries.hi = N3.frac (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanSeries_exact : atser q11EdgeS003G011082P01AtanRatio = q11EdgeS003G011082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082P01AtanRatio q11EdgeS003G011082P01AtanDown q11EdgeS003G011082P01AtanUp q11EdgeS003G011082P01AtanH0 q11EdgeS003G011082P01AtanP6 q11EdgeS003G011082P01AtanSeries
    q11EdgeS003G011082P01AtanDown_exact q11EdgeS003G011082P01AtanUp_exact q11EdgeS003G011082P01AtanH0_exact q11EdgeS003G011082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P01AtanDown = N3.frac (8496981805) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G011082P01AtanUp = N3.frac (135951708881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P01AtanH0 = N3.frac (1619320967049513752506491795684246538465715744890837738195856428218811193685160693858684463878244230110025563593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9e0de049a843e06c
  have hBridge7 : q11EdgeS003G011082P01AtanP6 = N3.frac (141636849948848356195020497501664863933486722946686107807003312571359018911860402950569070011447320353559069804931640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d8b3d383b2ac071a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (8496981805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8496981805 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G011082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (8496981805 : Int) * (1619320967049513752506491795684246538465715744890837738195856428218811193685160693858684463878244230110025563593 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (13759340793474722889144933932310820362477419300639469972657545596967527271473141314218417130809620958591120361934591425365 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanH0) = N3.frac (13759340793474722889144933932310820362477419300639469972657545596967527271473141314218417130809620958591120361934591425365) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8496981805 : Int) * (141636849948848356195020497501664863933486722946686107807003312571359018911860402950569070011447320353559069804931640625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1203485736932879663293248198873694306050637415087067843082375598493565347816728742570953702283039022760197583125229049659423828125 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanP6) = N3.frac (1203485736932879663293248198873694306050637415087067843082375598493565347816728742570953702283039022760197583125229049659423828125) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1203485736932879663293248198873694306050637415087067843082375598493565347816728742570953702283039022760197583125229049659423828125 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (92575825917913820253326784528745715850049031929774449467875046037966565216671441736227207867926078673861352548094542281494140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanP6) / (13 : Rat)) = N3.frac (92575825917913820253326784528745715850049031929774449467875046037966565216671441736227207867926078673861352548094542281494140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((13759340793474722889144933932310820362477419300639469972657545596967527271473141314218417130809620958591120361934591425365 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (92575825917913820253326784528745715850049031929774449467875046037966565216671441736227207867926078673861352548094542281494140625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanH0) - ((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanP6) / (13 : Rat))) = N3.frac (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((13759340793474722889144933932310820362477419300639469972657545596967527271473141314218417130809620958591120361934591425365 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (92575825917913820253326784528745715850049031929774449467875046037966565216671441736227207867926078673861352548094542281494140625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (64976649789550215597954767508789458935645121141503541631929990218811315553831677278782604177681050641969689516575344375066774757817070099252165 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanH0) + ((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanP6) / (13 : Rat))) = N3.frac (64976649789550215597954767508789458935645121141503541631929990218811315553831677278782604177681050641969689516575344375066774757817070099252165) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((135951708881 : Int) * 68719476736 - (8496981805 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS003G011082P01AtanUp - q11EdgeS003G011082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((64976649789550215597954767508789458935645121141503541631929990218811315553831677278782604177681050641969689516575344375066774757817070099252165 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 468 : Nat) : Int)) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Int) * ((693 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanH0) + ((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P01AtanUp - q11EdgeS003G011082P01AtanDown)) = N3.frac (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G011082P01AtanSeries.lo = N3.frac (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee2a31d8cb370a36
  have hBridge52 : q11EdgeS003G011082P01AtanSeries.hi = N3.frac (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e5711c0154277670
  have hInt53 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanH0) - ((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanP6) / (13 : Rat))) = q11EdgeS003G011082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanH0) + ((q11EdgeS003G011082P01AtanDown * q11EdgeS003G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P01AtanUp - q11EdgeS003G011082P01AtanDown)) = q11EdgeS003G011082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ba5b693f77524459 : q11EdgeS003G011082P01AtanShifted.lo = N3.frac (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94731b8581a5290e : q11EdgeS003G011082P01AtanShifted.hi = N3.frac (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanShifted_exact : atanS q11EdgeS003G011082P01AtanReduced = q11EdgeS003G011082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082P01AtanReduced q11EdgeS003G011082P01AtanRatio q11EdgeS003G011082P01AtanIndex q11EdgeS003G011082P01AtanSeries q11EdgeS003G011082P01AtanShifted
    q11EdgeS003G011082P01AtanIndex_exact q11EdgeS003G011082P01AtanRatio_exact q11EdgeS003G011082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P01AtanSeries.lo = N3.frac (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee2a31d8cb370a36
  have hBridge5 : q11EdgeS003G011082P01AtanSeries.hi = N3.frac (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e5711c0154277670
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 468 : Nat) : Int) + (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Int) * 1) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Int) * 1 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G011082P01AtanSeries.lo) = N3.frac (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 468 : Nat) : Int) + (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Int) * 1) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Int) * 1 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G011082P01AtanSeries.hi) = N3.frac (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G011082P01AtanShifted.lo = N3.frac (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ba5b693f77524459
  have hBridge17 : q11EdgeS003G011082P01AtanShifted.hi = N3.frac (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94731b8581a5290e
  have hInt18 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G011082P01AtanSeries.lo) = q11EdgeS003G011082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G011082P01AtanSeries.hi) = q11EdgeS003G011082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G011082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ac8ee1574d46293 : q11EdgeS003G011082P01AtanPositive.lo = N3.frac (72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8db3311566542263 : q11EdgeS003G011082P01AtanPositive.hi = N3.frac (72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P01AtanPositive_exact : atanP q11EdgeS003G011082P01AtanMagnitude = q11EdgeS003G011082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082P01AtanMagnitude q11EdgeS003G011082P01AtanReduced q11EdgeS003G011082P01AtanShifted q11EdgeS003G011082P01AtanPositive
    q11EdgeS003G011082P01AtanReduced_exact q11EdgeS003G011082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P01AtanMagnitude = N3.frac (19776567366437982743) (2445320323437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2445320323437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2445320323437499999 rfl
  have hInt7 : (1 : Int) * 2445320323437500000 < (19776567366437982743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17331247043000482742 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082P01AtanShifted.lo = N3.frac (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ba5b693f77524459
  have hBridge24 : q11EdgeS003G011082P01AtanShifted.hi = N3.frac (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94731b8581a5290e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 468 : Nat) : Int) - (64976649790030580622461198683211419193047910393123904355238850440459601141173160420359928816872726207827231698480717402365837926636439872095173 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059 : Int) * 100000000000000000000 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P01AtanShifted.hi) = N3.frac (72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 468 : Nat) : Int) - (64976649789421905503232538953918348012288279579335373673675322831848840740023055619392297559434639731864743971533372540435115722214919220345915 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613 : Int) * 200000000000000000000 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P01AtanShifted.lo) = N3.frac (72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082P01AtanPositive.lo = N3.frac (72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2ac8ee1574d46293
  have hBridge46 : q11EdgeS003G011082P01AtanPositive.hi = N3.frac (72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8db3311566542263
  have hInt47 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P01AtanShifted.hi) = q11EdgeS003G011082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P01AtanShifted.lo) = q11EdgeS003G011082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082P01AtanValue_exact : atanI q11EdgeS003G011082P01AtanArgument = q11EdgeS003G011082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082P01AtanArgument q11EdgeS003G011082P01AtanMagnitude q11EdgeS003G011082P01AtanPositive q11EdgeS003G011082P01AtanValue
    q11EdgeS003G011082P01AtanMagnitude_exact q11EdgeS003G011082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P01AtanArgument = N3.frac (19776567366437982743) (2445320323437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2445320323437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2445320323437499999 rfl
  have hInt7 : (0 : Int) * 2445320323437500000 ≤ (19776567366437982743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19776567366437982743 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P01AtanPositive.lo = N3.frac (72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2ac8ee1574d46293
  have hBridge10 : q11EdgeS003G011082P01AtanPositive.hi = N3.frac (72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8db3311566542263
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1591843670567 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) ≤ (72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32170753907765618729004690759073609750205043518053066802922706963395504701905142216988971042265704065307563940743207078401430490218963203392909192776892022784 rfl
  have hInt13 : (72924234754813300362283939491128871697195457638153722444412481989573658192799349179604069954637038832752446446810151979474775353812554117781005187568546634059 : Int) * 1099511627776 < ((1591843670567 : Int)+1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18199169685919938786063449127565104480502302777578074774584563839822797964353333869516068772198111028053278806571039052392517402644032457407090807223107977215 rfl
  have hBridge14 : (rdn q11EdgeS003G011082P01AtanPositive.lo) = N3.frac (1591843670567) 1099511627776 := root129_rdn_cert (1591843670567 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1591843670569 : Int)-1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) < (72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45625042773022755051487466408529160210982956002661327445032706965625090160199132190692317256837674615244621597577145668150779567536780438048497252586055794687 rfl
  have hInt17 : (72924234754871348145360177587308995268458354681980506054014688880259230473367368855855996663265389936249631501433937506770605046333831526313283986175928018613 : Int) * 1099511627776 ≤ (1591843670569 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4744880820662802463580673478109554019724390292969814132474563837593212506059343895812722557626140478116221149737100462643168325326215222751502747413944205312 rfl
  have hBridge18 : (rup q11EdgeS003G011082P01AtanPositive.hi) = N3.frac (1591843670569) 1099511627776 := root129_rup_cert (1591843670569 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082P01AtanValue.lo = N3.frac (1591843670567) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082P01AtanValue.hi = N3.frac (1591843670569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591843670567 : Int) * 1099511627776 = (1591843670567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082P01AtanPositive.lo) = q11EdgeS003G011082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591843670569 : Int) * 1099511627776 = (1591843670569 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082P01AtanPositive.hi) = q11EdgeS003G011082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082P01 : EV := ⟨⟨((-263284307157 : Rat) / 1099511627776), ((-131642153577 : Rat) / 549755813888)⟩, ⟨((192780178591 : Rat) / 274877906944), ((771120714365 : Rat) / 1099511627776)⟩, ⟨((1591843670567 : Rat) / 1099511627776), ((1591843670569 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082P01AtU_exact : edge q11EdgeS003G011082P01U q11EdgeS003G011082Y = q11EdgeS003G011082P01 := by
  refine q11Edge082_exact q11EdgeS003G011082P01U q11EdgeS003G011082Y q11EdgeS003G011082P01LogArgument q11EdgeS003G011082P01AtanArgument q11EdgeS003G011082P01LogValue q11EdgeS003G011082P01AtanValue q11EdgeS003G011082P01
    q11EdgeS003G011082P01LogArgument_exact q11EdgeS003G011082P01AtanArgument_exact q11EdgeS003G011082P01LogValue_exact q11EdgeS003G011082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P01U = N3.frac (19776567366437982743) (9882386726127222500) := rfl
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
  have hInt17 : 0 < (9882386726127222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9882386726127222499 rfl
  have hInt18 : (0 : Int) * 9882386726127222500 ≤ (19776567366437982743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19776567366437982743 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082P01LogValue.lo = N3.frac (192780178591) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G011082P01LogValue.hi = N3.frac (771120714365) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (192780178591 : Int) * (274877906944 : Int) = (192780178591 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.lo) = N3.frac (192780178591) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (771120714365 : Int) * (1099511627776 : Int) = (771120714365 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.hi) = N3.frac (771120714365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082P01AtanValue.lo = N3.frac (1591843670567) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082P01AtanValue.hi = N3.frac (1591843670569) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((192780178591 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-82097728353 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.lo) - (1 : Rat)) = N3.frac (-82097728353) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2716449778889019479860183040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19776567366437982743 : Int) * (-82097728353 : Int) * (2716449778889019479860183040000 : Int) = (-1623611255404630116456115812279 : Int) * 9882386726127222500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1623611255404630116456115812279) (2716449778889019479860183040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1591843670567 : Int) * (543289955777803895972036608 : Int) = (194628383968641681950703125 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082P01AtanValue.lo) = N3.frac (194628383968641681950703125) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2716449778889019479860183040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2716449778889019479860183040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1623611255404630116456115812279 : Int) * 543289955777803895972036608 + (194628383968641681950703125 : Int) * 2716449778889019479860183040000) * (2716449778889019479860183040000 : Int) = (-650469335561421706702600187279 : Int) * 2716449778889019479860183040000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P01AtanValue.lo)) = N3.frac (-650469335561421706702600187279) (2716449778889019479860183040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((771120714365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-328390913411 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.hi) - (1 : Rat)) = N3.frac (-328390913411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19776567366437982743 : Int) * (-328390913411 : Int) * (10865799115556077919440732160000 : Int) = (-6494445021598743898458025266373 : Int) * 9882386726127222500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.hi) - (1 : Rat))) = N3.frac (-6494445021598743898458025266373) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1591843670569 : Int) * (543289955777803895972036608 : Int) = (194628383968886213983046875 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082P01AtanValue.hi) = N3.frac (194628383968886213983046875) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6494445021598743898458025266373 : Int) * 543289955777803895972036608 + (194628383968886213983046875 : Int) * 10865799115556077919440732160000) * (10865799115556077919440732160000 : Int) = (-2601877342221019618797087766373 : Int) * 10865799115556077919440732160000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P01AtanValue.hi)) = N3.frac (-2601877342221019618797087766373) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2716449778889019479860183040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-263284307157 : Int) * 2716449778889019479860183040000 ≤ (-650469335561421706702600187279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69395384708825470746279018496 rfl
  have hInt80 : (-650469335561421706702600187279 : Int) * 1099511627776 < ((-263284307157 : Int)+1) * 2716449778889019479860183040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2647054394180194009113904021503 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P01AtanValue.lo))) = N3.frac (-263284307157) 1099511627776 := root129_rdn_cert (-263284307157 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10865799115556077919440732160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-263284307154 : Int)-1) * 10865799115556077919440732160000 < (-2601877342221019618797087766373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5667865343130094778413379223551 rfl
  have hInt84 : (-2601877342221019618797087766373 : Int) * 1099511627776 ≤ (-263284307154 : Int) * 10865799115556077919440732160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5197933772425983141027352936448 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P01AtanValue.hi))) = N3.frac (-263284307154) 1099511627776 := root129_rup_cert (-263284307154 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082P01.g.lo = N3.frac (-263284307157) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-263284307157 : Int) * 1099511627776 = (-263284307157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P01AtanValue.lo))) = q11EdgeS003G011082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082P01.g.hi = N3.frac (-131642153577) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-263284307154 : Int) * 549755813888 = (-131642153577 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P01AtanValue.hi))) = q11EdgeS003G011082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082P01.l.lo = N3.frac (192780178591) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (192780178591 : Int) * 274877906944 = (192780178591 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.lo) = q11EdgeS003G011082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082P01.l.hi = N3.frac (771120714365) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (771120714365 : Int) * 1099511627776 = (771120714365 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P01LogValue.hi) = q11EdgeS003G011082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082P01.a.lo = N3.frac (1591843670567) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1591843670567 : Int) * 1099511627776 = (1591843670567 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082P01AtanValue.lo = q11EdgeS003G011082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082P01.a.hi = N3.frac (1591843670569) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1591843670569 : Int) * 1099511627776 = (1591843670569 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082P01AtanValue.hi = q11EdgeS003G011082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082P01_exact : edge (q11EdgeS003G011082X - pinnedEdge 1) q11EdgeS003G011082Y = q11EdgeS003G011082P01 := by
  rw [q11EdgeS003G011082P01U_exact]
  exact q11EdgeS003G011082P01AtU_exact

end Li2Lean.P0.Q11Data
end
