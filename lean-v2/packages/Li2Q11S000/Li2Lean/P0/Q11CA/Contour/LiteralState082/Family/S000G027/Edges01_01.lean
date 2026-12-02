/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G027.Coordinates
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
def q11EdgeS000G027082P01U : Rat := ((317369731007253122047 : Rat) / 156319533497233202500)
def q11EdgeS000G027082P01LogArgument : Rat := ((100780521255372553353212288993428677470209 : Rat) / 24435796552792613261029722668406006250000)
def q11EdgeS000G027082P01AtanArgument : Rat := ((317369731007253122047 : Rat) / 7548184931250000000)
theorem q11EdgeS000G027082P01U_exact : q11EdgeS000G027082X - pinnedEdge 1 = q11EdgeS000G027082P01U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 32 - (12 : Int) * 312639066994466405000) * (156319533497233202500 : Int) = (317369731007253122047 : Int) * 312639066994466405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G027082X - pinnedEdge 1) = N3.frac (317369731007253122047) (156319533497233202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082P01U = N3.frac (317369731007253122047) (156319533497233202500) := rfl
  have hInt9 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317369731007253122047 : Int) * 156319533497233202500 = (317369731007253122047 : Int) * 156319533497233202500 := rfl
  have hBridge12 : (q11EdgeS000G027082X - pinnedEdge 1) = q11EdgeS000G027082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082P01LogArgument_exact : q11EdgeS000G027082P01U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082P01LogArgument := by
  have hBridge1 : q11EdgeS000G027082P01U = N3.frac (317369731007253122047) (156319533497233202500) := rfl
  have hInt2 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317369731007253122047 : Int) * (317369731007253122047 : Int) * (24435796552792613261029722668406006250000 : Int) = (100723546159616203785985726493428677470209 : Int) * 156319533497233202500 * 156319533497233202500 := rfl
  have hBridge6 : (q11EdgeS000G027082P01U * q11EdgeS000G027082P01U) = N3.frac (100723546159616203785985726493428677470209) (24435796552792613261029722668406006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01U ^ 2) = (q11EdgeS000G027082P01U * q11EdgeS000G027082P01U) := pow_two q11EdgeS000G027082P01U
  have hBridge8 : (q11EdgeS000G027082P01U ^ 2) = N3.frac (100723546159616203785985726493428677470209) (24435796552792613261029722668406006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100723546159616203785985726493428677470209 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 24435796552792613261029722668406006250000) * (24435796552792613261029722668406006250000 : Int) = (100780521255372553353212288993428677470209 : Int) * 24435796552792613261029722668406006250000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082P01U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (100780521255372553353212288993428677470209) (24435796552792613261029722668406006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082P01LogArgument = N3.frac (100780521255372553353212288993428677470209) (24435796552792613261029722668406006250000) := rfl
  have hInt23 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100780521255372553353212288993428677470209 : Int) * 24435796552792613261029722668406006250000 = (100780521255372553353212288993428677470209 : Int) * 24435796552792613261029722668406006250000 := rfl
  have hBridge26 : ((q11EdgeS000G027082P01U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082P01AtanArgument_exact : q11EdgeS000G027082P01U / q11EdgeS000G027082Y = q11EdgeS000G027082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G027082P01U = N3.frac (317369731007253122047) (156319533497233202500) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317369731007253122047 : Int) * 62527813398893281 * (7548184931250000000 : Int) = (317369731007253122047 : Int) * 156319533497233202500 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082P01U / q11EdgeS000G027082Y) = N3.frac (317369731007253122047) (7548184931250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082P01AtanArgument = N3.frac (317369731007253122047) (7548184931250000000) := rfl
  have hInt10 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317369731007253122047 : Int) * 7548184931250000000 = (317369731007253122047 : Int) * 7548184931250000000 := rfl
  have hBridge13 : (q11EdgeS000G027082P01U / q11EdgeS000G027082Y) = q11EdgeS000G027082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082P01LogK : Int := 2
def q11EdgeS000G027082P01LogDown : Rat := ((566839281943 : Rat) / 549755813888)
def q11EdgeS000G027082P01LogUp : Rat := ((1133678563887 : Rat) / 1099511627776)
def q11EdgeS000G027082P01LogY : Rat := ((17083468055 : Rat) / 1116595095831)
theorem q11EdgeS000G027082P01LogK_exact : logRed q11EdgeS000G027082P01LogArgument = q11EdgeS000G027082P01LogK := by
  have hBridge1 : q11EdgeS000G027082P01LogArgument = N3.frac (100780521255372553353212288993428677470209) (24435796552792613261029722668406006250000) := rfl
  have hInt2 : (24435796552792613261029722668406006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5535621924367835165128538922856077335311 : Int) * 100780521255372553353212288993428677470209 + (22830557694535315266125358167772154426769 : Int) * 24435796552792613261029722668406006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082P01LogArgument.num = (100780521255372553353212288993428677470209 : Int) ∧ q11EdgeS000G027082P01LogArgument.den = (24435796552792613261029722668406006250000 : Nat) := N3.canonical hInt2 (-5535621924367835165128538922856077335311) (22830557694535315266125358167772154426769) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100780521255372553353212288993428677470209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100780521255372553353212288993428677470209 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100780521255372553353212288993428677470209 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24435796552792613261029722668406006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24435796552792613261029722668406006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24435796552792613261029722668406006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100780521255372553353212288993428677470209 : Int) * 1 * (97743186211170453044118890673624025000000 : Int) = (100780521255372553353212288993428677470209 : Int) * 24435796552792613261029722668406006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082P01LogArgument / pow2z (2 : Int)) = N3.frac (100780521255372553353212288993428677470209) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100780521255372553353212288993428677470209 : Int) * 3 ≤ (4 : Int) * 97743186211170453044118890673624025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88631181078564152116838695714210067589373 rfl
  have hBridge42 : (q11EdgeS000G027082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt45 : (2 : Int) * 97743186211170453044118890673624025000000 ≤ (100780521255372553353212288993428677470209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106855191343776753971399085633037982410627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G027082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G027082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100780521255372553353212288993428677470209 : Int) - (Nat.log2 24435796552792613261029722668406006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G027082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G027082P01LogDown_exact : rdn (q11EdgeS000G027082P01LogArgument / pow2z q11EdgeS000G027082P01LogK) = q11EdgeS000G027082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P01LogArgument = N3.frac (100780521255372553353212288993428677470209) (24435796552792613261029722668406006250000) := rfl
  have hInt10 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100780521255372553353212288993428677470209 : Int) * 1 * (97743186211170453044118890673624025000000 : Int) = (100780521255372553353212288993428677470209 : Int) * 24435796552792613261029722668406006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P01LogArgument / pow2z q11EdgeS000G027082P01LogK) = N3.frac (100780521255372553353212288993428677470209) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97743186211170453044118890673624025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133678563886 : Int) * 97743186211170453044118890673624025000000 ≤ (100780521255372553353212288993428677470209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86846384491149972534169931521434186925184 rfl
  have hInt18 : (100780521255372553353212288993428677470209 : Int) * 1099511627776 < ((1133678563886 : Int)+1) * 97743186211170453044118890673624025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10896801720020480509948959152189838074815 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082P01LogArgument / pow2z q11EdgeS000G027082P01LogK)) = N3.frac (1133678563886) 1099511627776 := root129_rdn_cert (1133678563886 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P01LogDown = N3.frac (566839281943) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133678563886 : Int) * 549755813888 = (566839281943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082P01LogArgument / pow2z q11EdgeS000G027082P01LogK)) = q11EdgeS000G027082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P01LogUp_exact : rup (q11EdgeS000G027082P01LogArgument / pow2z q11EdgeS000G027082P01LogK) = q11EdgeS000G027082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P01LogArgument = N3.frac (100780521255372553353212288993428677470209) (24435796552792613261029722668406006250000) := rfl
  have hInt10 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100780521255372553353212288993428677470209 : Int) * 1 * (97743186211170453044118890673624025000000 : Int) = (100780521255372553353212288993428677470209 : Int) * 24435796552792613261029722668406006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P01LogArgument / pow2z q11EdgeS000G027082P01LogK) = N3.frac (100780521255372553353212288993428677470209) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97743186211170453044118890673624025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133678563887 : Int)-1) * 97743186211170453044118890673624025000000 < (100780521255372553353212288993428677470209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86846384491149972534169931521434186925183 rfl
  have hInt18 : (100780521255372553353212288993428677470209 : Int) * 1099511627776 ≤ (1133678563887 : Int) * 97743186211170453044118890673624025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10896801720020480509948959152189838074816 rfl
  have hBridge19 : (rup (q11EdgeS000G027082P01LogArgument / pow2z q11EdgeS000G027082P01LogK)) = N3.frac (1133678563887) 1099511627776 := root129_rup_cert (1133678563887 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P01LogUp = N3.frac (1133678563887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133678563887 : Int) * 1099511627776 = (1133678563887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082P01LogArgument / pow2z q11EdgeS000G027082P01LogK)) = q11EdgeS000G027082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P01LogY_exact : logCoordinate q11EdgeS000G027082P01LogDown = q11EdgeS000G027082P01LogY := by
  have hBridge1 : q11EdgeS000G027082P01LogDown = N3.frac (566839281943) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566839281943 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17083468055 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082P01LogDown - (1 : Rat)) = N3.frac (17083468055) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566839281943 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116595095831 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082P01LogDown + (1 : Rat)) = N3.frac (1116595095831) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17083468055 : Int) * 549755813888 * (1116595095831 : Int) = (17083468055 : Int) * 549755813888 * (1116595095831 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082P01LogDown - (1 : Rat)) / (q11EdgeS000G027082P01LogDown + (1 : Rat))) = N3.frac (17083468055) (1116595095831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082P01LogDown = ((q11EdgeS000G027082P01LogDown - (1 : Rat)) / (q11EdgeS000G027082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082P01LogDown = N3.frac (17083468055) (1116595095831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt23 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17083468055 : Int) * 1116595095831 = (17083468055 : Int) * 1116595095831 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082P01LogDown = q11EdgeS000G027082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082P01LogH0 : Rat := ((231996682981255885626314396301650719205929546926761254968218658316481477914001108010203245735698947569329620185984739106652 : Rat) / 231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677)
def q11EdgeS000G027082P01LogH1 : Rat := ((62029202874425766475879656278748822041684270613879577866617484587822631030438798842198260365681679 : Rat) / 186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757)
def q11EdgeS000G027082P01LogH2 : Rat := ((149258008314811319736909301896350452420757040515711617794220919807565026912 : Rat) / 746165261076279778769175951267052011642257028315901420440775092262687915185)
def q11EdgeS000G027082P01LogH3 : Rat := ((17102304133712646706484359080026716696236100068631 : Rat) / 119694333129917409690658135626638761258579694753517)
def q11EdgeS000G027082P01LogH4 : Rat := ((1524139699144368517637044 : Rat) / 13714630688372240809386171)
def q11EdgeS000G027082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P01LogP1 : Rat := ((291844880786205483025 : Rat) / 1246784608033840073580561)
def q11EdgeS000G027082P01LogP2 : Rat := ((85173434441114490315665385538573563150625 : Rat) / 1554471858830096229748806956190113782578957074721)
def q11EdgeS000G027082P01LogP3 : Rat := ((24857430820618746658111115340613126070493653036332468955640625 : Rat) / 1938091587211116308491366107187148082187680593028315377768246992890098481)
def q11EdgeS000G027082P01LogP4 : Rat := ((7254513934494828049271923328957750874956321893057767728089190156010254876437890625 : Rat) / 2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841)
def q11EdgeS000G027082P01LogP5 : Rat := ((2117192754374509584641498047151026309585517264583468485380927001268612720070548558889463490240244140625 : Rat) / 3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801)
def q11EdgeS000G027082P01LogP6 : Rat := ((617891867001846776898589330331586708817795000672455398646100960952774991210117287057993147391953523318839767874004150390625 : Rat) / 3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361)
theorem q11EdgeS000G027082P01LogH6_exact : hsum (q11EdgeS000G027082P01LogY ^ 2) 6 0 = q11EdgeS000G027082P01LogH6 := by
  have hBridge1 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt2 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge6 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge8 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082P01LogH5_exact : hsum (q11EdgeS000G027082P01LogY ^ 2) 5 1 = q11EdgeS000G027082P01LogH5 := by
  have hBridge1 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt2 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge6 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge8 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (291844880786205483025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1246784608033840073580561 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH6)) = q11EdgeS000G027082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 5 0 q11EdgeS000G027082P01LogH6 q11EdgeS000G027082P01LogH5 q11EdgeS000G027082P01LogH6_exact hBridge32
theorem q11EdgeS000G027082P01LogH4_exact : hsum (q11EdgeS000G027082P01LogY ^ 2) 4 2 = q11EdgeS000G027082P01LogH4 := by
  have hBridge1 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt2 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge6 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge8 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P01LogH4 = N3.frac (1524139699144368517637044) (13714630688372240809386171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13714630688372240809386171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (291844880786205483025 : Int) * (1 : Int) * (13714630688372240809386171 : Int) = (291844880786205483025 : Int) * 1246784608033840073580561 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH5) = N3.frac (291844880786205483025) (13714630688372240809386171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13714630688372240809386171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13714630688372240809386171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13714630688372240809386171 + (291844880786205483025 : Int) * 9) * (13714630688372240809386171 : Int) = (1524139699144368517637044 : Int) * 9 * 13714630688372240809386171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH5)) = N3.frac (1524139699144368517637044) (13714630688372240809386171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13714630688372240809386171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13714630688372240809386171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1524139699144368517637044 : Int) * 13714630688372240809386171 = (1524139699144368517637044 : Int) * 13714630688372240809386171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH5)) = q11EdgeS000G027082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 4 1 q11EdgeS000G027082P01LogH5 q11EdgeS000G027082P01LogH4 q11EdgeS000G027082P01LogH5_exact hBridge32
theorem q11EdgeS000G027082P01LogH3_exact : hsum (q11EdgeS000G027082P01LogY ^ 2) 3 3 = q11EdgeS000G027082P01LogH3 := by
  have hBridge1 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt2 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge6 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge8 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P01LogH3 = N3.frac (17102304133712646706484359080026716696236100068631) (119694333129917409690658135626638761258579694753517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P01LogH4 = N3.frac (1524139699144368517637044) (13714630688372240809386171) := rfl
  have hInt19 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13714630688372240809386171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17099190447131058527236876518091251608368527821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (291844880786205483025 : Int) * (1524139699144368517637044 : Int) * (17099190447131058527236876518091251608368527821931 : Int) = (444812368798311321068937419352155409653178100 : Int) * 1246784608033840073580561 * 13714630688372240809386171 := rfl
  have hBridge23 : ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH4) = N3.frac (444812368798311321068937419352155409653178100) (17099190447131058527236876518091251608368527821931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17099190447131058527236876518091251608368527821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119694333129917409690658135626638761258579694753517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17099190447131058527236876518091251608368527821931 + (444812368798311321068937419352155409653178100 : Int) * 7) * (119694333129917409690658135626638761258579694753517 : Int) = (17102304133712646706484359080026716696236100068631 : Int) * 7 * 17099190447131058527236876518091251608368527821931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH4)) = N3.frac (17102304133712646706484359080026716696236100068631) (119694333129917409690658135626638761258579694753517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119694333129917409690658135626638761258579694753517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119694333129917409690658135626638761258579694753517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17102304133712646706484359080026716696236100068631 : Int) * 119694333129917409690658135626638761258579694753517 = (17102304133712646706484359080026716696236100068631 : Int) * 119694333129917409690658135626638761258579694753517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH4)) = q11EdgeS000G027082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 3 2 q11EdgeS000G027082P01LogH4 q11EdgeS000G027082P01LogH3 q11EdgeS000G027082P01LogH4_exact hBridge32
theorem q11EdgeS000G027082P01LogH2_exact : hsum (q11EdgeS000G027082P01LogY ^ 2) 2 4 = q11EdgeS000G027082P01LogH2 := by
  have hBridge1 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt2 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge6 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge8 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P01LogH2 = N3.frac (149258008314811319736909301896350452420757040515711617794220919807565026912) (746165261076279778769175951267052011642257028315901420440775092262687915185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P01LogH3 = N3.frac (17102304133712646706484359080026716696236100068631) (119694333129917409690658135626638761258579694753517) := rfl
  have hInt19 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119694333129917409690658135626638761258579694753517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149233052215255955753835190253410402328451405663180284088155018452537583037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (291844880786205483025 : Int) * (17102304133712646706484359080026716696236100068631 : Int) * (149233052215255955753835190253410402328451405663180284088155018452537583037 : Int) = (4991219911072796614822328588010018461126970506266741213180271005488775 : Int) * 1246784608033840073580561 * 119694333129917409690658135626638761258579694753517 := rfl
  have hBridge23 : ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH3) = N3.frac (4991219911072796614822328588010018461126970506266741213180271005488775) (149233052215255955753835190253410402328451405663180284088155018452537583037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149233052215255955753835190253410402328451405663180284088155018452537583037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (746165261076279778769175951267052011642257028315901420440775092262687915185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149233052215255955753835190253410402328451405663180284088155018452537583037 + (4991219911072796614822328588010018461126970506266741213180271005488775 : Int) * 5) * (746165261076279778769175951267052011642257028315901420440775092262687915185 : Int) = (149258008314811319736909301896350452420757040515711617794220919807565026912 : Int) * 5 * 149233052215255955753835190253410402328451405663180284088155018452537583037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH3)) = N3.frac (149258008314811319736909301896350452420757040515711617794220919807565026912) (746165261076279778769175951267052011642257028315901420440775092262687915185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (746165261076279778769175951267052011642257028315901420440775092262687915185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (746165261076279778769175951267052011642257028315901420440775092262687915185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149258008314811319736909301896350452420757040515711617794220919807565026912 : Int) * 746165261076279778769175951267052011642257028315901420440775092262687915185 = (149258008314811319736909301896350452420757040515711617794220919807565026912 : Int) * 746165261076279778769175951267052011642257028315901420440775092262687915185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH3)) = q11EdgeS000G027082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 2 3 q11EdgeS000G027082P01LogH3 q11EdgeS000G027082P01LogH2 q11EdgeS000G027082P01LogH3_exact hBridge32
theorem q11EdgeS000G027082P01LogH1_exact : hsum (q11EdgeS000G027082P01LogY ^ 2) 1 5 = q11EdgeS000G027082P01LogH1 := by
  have hBridge1 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt2 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge6 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge8 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P01LogH1 = N3.frac (62029202874425766475879656278748822041684270613879577866617484587822631030438798842198260365681679) (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P01LogH2 = N3.frac (149258008314811319736909301896350452420757040515711617794220919807565026912) (746165261076279778769175951267052011642257028315901420440775092262687915185) := rfl
  have hInt19 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (746165261076279778769175951267052011642257028315901420440775092262687915185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (291844880786205483025 : Int) * (149258008314811319736909301896350452420757040515711617794220919807565026912 : Int) * (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 : Int) = (8712037128604515270751125335663732768543460785720312956916963320847616336439172518489216833760 : Int) * 1246784608033840073580561 * 746165261076279778769175951267052011642257028315901420440775092262687915185 := rfl
  have hBridge23 : ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH2) = N3.frac (8712037128604515270751125335663732768543460785720312956916963320847616336439172518489216833760) (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 + (8712037128604515270751125335663732768543460785720312956916963320847616336439172518489216833760 : Int) * 3) * (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 : Int) = (62029202874425766475879656278748822041684270613879577866617484587822631030438798842198260365681679 : Int) * 3 * 186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH2)) = N3.frac (62029202874425766475879656278748822041684270613879577866617484587822631030438798842198260365681679) (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62029202874425766475879656278748822041684270613879577866617484587822631030438798842198260365681679 : Int) * 186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 = (62029202874425766475879656278748822041684270613879577866617484587822631030438798842198260365681679 : Int) * 186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH2)) = q11EdgeS000G027082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 1 4 q11EdgeS000G027082P01LogH2 q11EdgeS000G027082P01LogH1 q11EdgeS000G027082P01LogH2_exact hBridge32
theorem q11EdgeS000G027082P01LogH0_exact : hsum (q11EdgeS000G027082P01LogY ^ 2) 0 6 = q11EdgeS000G027082P01LogH0 := by
  have hBridge1 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt2 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge6 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge8 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P01LogH0 = N3.frac (231996682981255885626314396301650719205929546926761254968218658316481477914001108010203245735698947569329620185984739106652) (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P01LogH1 = N3.frac (62029202874425766475879656278748822041684270613879577866617484587822631030438798842198260365681679) (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757) := rfl
  have hInt19 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (291844880786205483025 : Int) * (62029202874425766475879656278748822041684270613879577866617484587822631030438798842198260365681679 : Int) * (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 : Int) = (18102905318150142293604749332787513695301392631127360399463642581242043707642272257757979554062419769568997571587998975 : Int) * 1246784608033840073580561 * 186061472511891485881826715460239474926747181459281572660981702873505350242307079009039313446543757 := rfl
  have hBridge23 : ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH1) = N3.frac (18102905318150142293604749332787513695301392631127360399463642581242043707642272257757979554062419769568997571587998975) (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 + (18102905318150142293604749332787513695301392631127360399463642581242043707642272257757979554062419769568997571587998975 : Int) * 1) * (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 : Int) = (231996682981255885626314396301650719205929546926761254968218658316481477914001108010203245735698947569329620185984739106652 : Int) * 1 * 231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH1)) = N3.frac (231996682981255885626314396301650719205929546926761254968218658316481477914001108010203245735698947569329620185984739106652) (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231996682981255885626314396301650719205929546926761254968218658316481477914001108010203245735698947569329620185984739106652 : Int) * 231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 = (231996682981255885626314396301650719205929546926761254968218658316481477914001108010203245735698947569329620185984739106652 : Int) * 231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P01LogY ^ 2) * q11EdgeS000G027082P01LogH1)) = q11EdgeS000G027082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 0 5 q11EdgeS000G027082P01LogH1 q11EdgeS000G027082P01LogH0 q11EdgeS000G027082P01LogH1_exact hBridge32
theorem q11EdgeS000G027082P01LogP0_exact : (q11EdgeS000G027082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P01LogP0 := by
  have hBridge1 : q11EdgeS000G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082P01LogP1_exact : (q11EdgeS000G027082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P01LogP1 := by
  have hBridge1 : q11EdgeS000G027082P01LogP1 = N3.frac (291844880786205483025) (1246784608033840073580561) := rfl
  have hBridge2 : q11EdgeS000G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt4 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge8 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge10 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (291844880786205483025 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1 * 1246784608033840073580561 := rfl
  have hBridge15 : (q11EdgeS000G027082P01LogP0 * (q11EdgeS000G027082P01LogY ^ 2)) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (291844880786205483025 : Int) * 1246784608033840073580561 = (291844880786205483025 : Int) * 1246784608033840073580561 := rfl
  have hBridge19 : (q11EdgeS000G027082P01LogP0 * (q11EdgeS000G027082P01LogY ^ 2)) = q11EdgeS000G027082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 0 q11EdgeS000G027082P01LogP0 q11EdgeS000G027082P01LogP1 q11EdgeS000G027082P01LogP0_exact hBridge19
theorem q11EdgeS000G027082P01LogP2_exact : (q11EdgeS000G027082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P01LogP2 := by
  have hBridge1 : q11EdgeS000G027082P01LogP2 = N3.frac (85173434441114490315665385538573563150625) (1554471858830096229748806956190113782578957074721) := rfl
  have hBridge2 : q11EdgeS000G027082P01LogP1 = N3.frac (291844880786205483025) (1246784608033840073580561) := rfl
  have hBridge3 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt4 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge8 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge10 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge9.trans hBridge8
  have hInt11 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1554471858830096229748806956190113782578957074721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291844880786205483025 : Int) * (291844880786205483025 : Int) * (1554471858830096229748806956190113782578957074721 : Int) = (85173434441114490315665385538573563150625 : Int) * 1246784608033840073580561 * 1246784608033840073580561 := rfl
  have hBridge15 : (q11EdgeS000G027082P01LogP1 * (q11EdgeS000G027082P01LogY ^ 2)) = N3.frac (85173434441114490315665385538573563150625) (1554471858830096229748806956190113782578957074721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1554471858830096229748806956190113782578957074721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1554471858830096229748806956190113782578957074721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85173434441114490315665385538573563150625 : Int) * 1554471858830096229748806956190113782578957074721 = (85173434441114490315665385538573563150625 : Int) * 1554471858830096229748806956190113782578957074721 := rfl
  have hBridge19 : (q11EdgeS000G027082P01LogP1 * (q11EdgeS000G027082P01LogY ^ 2)) = q11EdgeS000G027082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 1 q11EdgeS000G027082P01LogP1 q11EdgeS000G027082P01LogP2 q11EdgeS000G027082P01LogP1_exact hBridge19
theorem q11EdgeS000G027082P01LogP3_exact : (q11EdgeS000G027082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P01LogP3 := by
  have hBridge1 : q11EdgeS000G027082P01LogP3 = N3.frac (24857430820618746658111115340613126070493653036332468955640625) (1938091587211116308491366107187148082187680593028315377768246992890098481) := rfl
  have hBridge2 : q11EdgeS000G027082P01LogP2 = N3.frac (85173434441114490315665385538573563150625) (1554471858830096229748806956190113782578957074721) := rfl
  have hBridge3 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt4 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge8 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge10 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge9.trans hBridge8
  have hInt11 : (1554471858830096229748806956190113782578957074721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1938091587211116308491366107187148082187680593028315377768246992890098481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85173434441114490315665385538573563150625 : Int) * (291844880786205483025 : Int) * (1938091587211116308491366107187148082187680593028315377768246992890098481 : Int) = (24857430820618746658111115340613126070493653036332468955640625 : Int) * 1554471858830096229748806956190113782578957074721 * 1246784608033840073580561 := rfl
  have hBridge15 : (q11EdgeS000G027082P01LogP2 * (q11EdgeS000G027082P01LogY ^ 2)) = N3.frac (24857430820618746658111115340613126070493653036332468955640625) (1938091587211116308491366107187148082187680593028315377768246992890098481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1938091587211116308491366107187148082187680593028315377768246992890098481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1938091587211116308491366107187148082187680593028315377768246992890098481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24857430820618746658111115340613126070493653036332468955640625 : Int) * 1938091587211116308491366107187148082187680593028315377768246992890098481 = (24857430820618746658111115340613126070493653036332468955640625 : Int) * 1938091587211116308491366107187148082187680593028315377768246992890098481 := rfl
  have hBridge19 : (q11EdgeS000G027082P01LogP2 * (q11EdgeS000G027082P01LogY ^ 2)) = q11EdgeS000G027082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 2 q11EdgeS000G027082P01LogP2 q11EdgeS000G027082P01LogP3 q11EdgeS000G027082P01LogP2_exact hBridge19
theorem q11EdgeS000G027082P01LogP4_exact : (q11EdgeS000G027082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P01LogP4 := by
  have hBridge1 : q11EdgeS000G027082P01LogP4 = N3.frac (7254513934494828049271923328957750874956321893057767728089190156010254876437890625) (2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841) := rfl
  have hBridge2 : q11EdgeS000G027082P01LogP3 = N3.frac (24857430820618746658111115340613126070493653036332468955640625) (1938091587211116308491366107187148082187680593028315377768246992890098481) := rfl
  have hBridge3 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt4 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge8 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge10 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge9.trans hBridge8
  have hInt11 : (1938091587211116308491366107187148082187680593028315377768246992890098481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24857430820618746658111115340613126070493653036332468955640625 : Int) * (291844880786205483025 : Int) * (2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841 : Int) = (7254513934494828049271923328957750874956321893057767728089190156010254876437890625 : Int) * 1938091587211116308491366107187148082187680593028315377768246992890098481 * 1246784608033840073580561 := rfl
  have hBridge15 : (q11EdgeS000G027082P01LogP3 * (q11EdgeS000G027082P01LogY ^ 2)) = N3.frac (7254513934494828049271923328957750874956321893057767728089190156010254876437890625) (2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7254513934494828049271923328957750874956321893057767728089190156010254876437890625 : Int) * 2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841 = (7254513934494828049271923328957750874956321893057767728089190156010254876437890625 : Int) * 2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841 := rfl
  have hBridge19 : (q11EdgeS000G027082P01LogP3 * (q11EdgeS000G027082P01LogY ^ 2)) = q11EdgeS000G027082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 3 q11EdgeS000G027082P01LogP3 q11EdgeS000G027082P01LogP4 q11EdgeS000G027082P01LogP3_exact hBridge19
theorem q11EdgeS000G027082P01LogP5_exact : (q11EdgeS000G027082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P01LogP5 := by
  have hBridge1 : q11EdgeS000G027082P01LogP5 = N3.frac (2117192754374509584641498047151026309585517264583468485380927001268612720070548558889463490240244140625) (3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801) := rfl
  have hBridge2 : q11EdgeS000G027082P01LogP4 = N3.frac (7254513934494828049271923328957750874956321893057767728089190156010254876437890625) (2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841) := rfl
  have hBridge3 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt4 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge8 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge10 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge9.trans hBridge8
  have hInt11 : (2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7254513934494828049271923328957750874956321893057767728089190156010254876437890625 : Int) * (291844880786205483025 : Int) * (3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801 : Int) = (2117192754374509584641498047151026309585517264583468485380927001268612720070548558889463490240244140625 : Int) * 2416382759894694621841905395587525648399314044925734709882879258097472081068923104013497577227841 * 1246784608033840073580561 := rfl
  have hBridge15 : (q11EdgeS000G027082P01LogP4 * (q11EdgeS000G027082P01LogY ^ 2)) = N3.frac (2117192754374509584641498047151026309585517264583468485380927001268612720070548558889463490240244140625) (3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2117192754374509584641498047151026309585517264583468485380927001268612720070548558889463490240244140625 : Int) * 3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801 = (2117192754374509584641498047151026309585517264583468485380927001268612720070548558889463490240244140625 : Int) * 3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801 := rfl
  have hBridge19 : (q11EdgeS000G027082P01LogP4 * (q11EdgeS000G027082P01LogY ^ 2)) = q11EdgeS000G027082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 4 q11EdgeS000G027082P01LogP4 q11EdgeS000G027082P01LogP5 q11EdgeS000G027082P01LogP4_exact hBridge19
theorem q11EdgeS000G027082P01LogP6_exact : (q11EdgeS000G027082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P01LogP6 := by
  have hBridge1 : q11EdgeS000G027082P01LogP6 = N3.frac (617891867001846776898589330331586708817795000672455398646100960952774991210117287057993147391953523318839767874004150390625) (3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361) := rfl
  have hBridge2 : q11EdgeS000G027082P01LogP5 = N3.frac (2117192754374509584641498047151026309585517264583468485380927001268612720070548558889463490240244140625) (3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801) := rfl
  have hBridge3 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hInt4 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge8 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge10 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge9.trans hBridge8
  have hInt11 : (3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2117192754374509584641498047151026309585517264583468485380927001268612720070548558889463490240244140625 : Int) * (291844880786205483025 : Int) * (3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361 : Int) = (617891867001846776898589330331586708817795000672455398646100960952774991210117287057993147391953523318839767874004150390625 : Int) * 3012708832155035525766503786393739372626418773170521137763885645115587478834980074518772568261621885059221444005365598801 * 1246784608033840073580561 := rfl
  have hBridge15 : (q11EdgeS000G027082P01LogP5 * (q11EdgeS000G027082P01LogY ^ 2)) = N3.frac (617891867001846776898589330331586708817795000672455398646100960952774991210117287057993147391953523318839767874004150390625) (3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (617891867001846776898589330331586708817795000672455398646100960952774991210117287057993147391953523318839767874004150390625 : Int) * 3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361 = (617891867001846776898589330331586708817795000672455398646100960952774991210117287057993147391953523318839767874004150390625 : Int) * 3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361 := rfl
  have hBridge19 : (q11EdgeS000G027082P01LogP5 * (q11EdgeS000G027082P01LogY ^ 2)) = q11EdgeS000G027082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01LogY ^ 2) 5 q11EdgeS000G027082P01LogP5 q11EdgeS000G027082P01LogP6 q11EdgeS000G027082P01LogP5_exact hBridge19
def q11EdgeS000G027082P01LogPositive : QI := ⟨((1557893590419 : Rat) / 1099511627776), ((1557893590421 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P01LogPositive_exact : logPos q11EdgeS000G027082P01LogArgument q11EdgeS000G027082P01LogK = q11EdgeS000G027082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082P01LogArgument q11EdgeS000G027082P01LogK q11EdgeS000G027082P01LogDown q11EdgeS000G027082P01LogUp q11EdgeS000G027082P01LogY q11EdgeS000G027082P01LogH0 q11EdgeS000G027082P01LogP6 q11EdgeS000G027082P01LogPositive
    q11EdgeS000G027082P01LogDown_exact q11EdgeS000G027082P01LogUp_exact q11EdgeS000G027082P01LogY_exact q11EdgeS000G027082P01LogH0_exact q11EdgeS000G027082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P01LogDown = N3.frac (566839281943) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G027082P01LogUp = N3.frac (1133678563887) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082P01LogY = N3.frac (17083468055) (1116595095831) := rfl
  have hBridge7 : q11EdgeS000G027082P01LogH0 = N3.frac (231996682981255885626314396301650719205929546926761254968218658316481477914001108010203245735698947569329620185984739106652) (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677) := rfl
  have hBridge8 : q11EdgeS000G027082P01LogP6 = N3.frac (617891867001846776898589330331586708817795000672455398646100960952774991210117287057993147391953523318839767874004150390625) (3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566839281943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566839281942 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116595095831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116595095830 rfl
  have hInt15 : (0 : Int) * 1116595095831 ≤ (17083468055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17083468055 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G027082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17083468055 : Int) * (231996682981255885626314396301650719205929546926761254968218658316481477914001108010203245735698947569329620185984739106652 : Int) * (259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 : Int) = (3963307922576247085877875656605860205322272381503949323861273489604571407943025965926911762583127943897762464212553449245998680001860 : Int) * 1116595095831 * 231978580075937735484020791552317931692234245534130127607819194673900235870293465737945487756144885149560051188413151107677 := rfl
  have hBridge21 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0) = N3.frac (3963307922576247085877875656605860205322272381503949323861273489604571407943025965926911762583127943897762464212553449245998680001860) (259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3963307922576247085877875656605860205322272381503949323861273489604571407943025965926911762583127943897762464212553449245998680001860 : Int) * (259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 : Int) = (7926615845152494171755751313211720410644544763007898647722546979209142815886051931853823525166255887795524928425106898491997360003720 : Int) * 1 * 259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) = N3.frac (7926615845152494171755751313211720410644544763007898647722546979209142815886051931853823525166255887795524928425106898491997360003720) (259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4194153382832605940798257529502268525305248919944622335930783975686319052707866687404648785061544672974447306961882738659975821334775031485641475023033911991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17083468055 : Int) * (617891867001846776898589330331586708817795000672455398646100960952774991210117287057993147391953523318839767874004150390625 : Int) * (4194153382832605940798257529502268525305248919944622335930783975686319052707866687404648785061544672974447306961882738659975821334775031485641475023033911991 : Int) = (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375 : Int) * 1116595095831 * 3756199000418504051775796724663725526315063212396437050826687346722888718744681716632310908136395054030846353540760824197963700016313609878507361 := rfl
  have hBridge31 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) = N3.frac (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375) (4194153382832605940798257529502268525305248919944622335930783975686319052707866687404648785061544672974447306961882738659975821334775031485641475023033911991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116595095831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17083468055 : Int) * (17083468055 : Int) * (1246784608033840073580561 : Int) = (291844880786205483025 : Int) * 1116595095831 * 1116595095831 := rfl
  have hBridge36 : (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) = N3.frac (291844880786205483025) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G027082P01LogY ^ 2) = (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogY) := pow_two q11EdgeS000G027082P01LogY
  have hBridge38 : (q11EdgeS000G027082P01LogY ^ 2) = N3.frac (291844880786205483025) (1246784608033840073580561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1246784608033840073580561 - (291844880786205483025 : Int) * 1) * (1246784608033840073580561 : Int) = (1246492763153053868097536 : Int) * 1 * 1246784608033840073580561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2)) = N3.frac (1246492763153053868097536) (1246784608033840073580561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4194153382832605940798257529502268525305248919944622335930783975686319052707866687404648785061544672974447306961882738659975821334775031485641475023033911991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1246784608033840073580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4193171623685015774586230021701875287049646487145899368543019450776236278385732006792892365825784941263362511542400246257578264314611151651695117148897673216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1246492763153053868097536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375 : Int) * 1246784608033840073580561 * (4193171623685015774586230021701875287049646487145899368543019450776236278385732006792892365825784941263362511542400246257578264314611151651695117148897673216 : Int) = (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375 : Int) * 4194153382832605940798257529502268525305248919944622335930783975686319052707866687404648785061544672974447306961882738659975821334775031485641475023033911991 * (1246492763153053868097536 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))) = N3.frac (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375) (4193171623685015774586230021701875287049646487145899368543019450776236278385732006792892365825784941263362511542400246257578264314611151651695117148897673216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4193171623685015774586230021701875287049646487145899368543019450776236278385732006792892365825784941263362511542400246257578264314611151651695117148897673216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2096585811842507887293115010850937643524823243572949684271509725388118139192866003396446182912892470631681255771200123128789132157305575825847558574448836608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375 : Int) * (2096585811842507887293115010850937643524823243572949684271509725388118139192866003396446182912892470631681255771200123128789132157305575825847558574448836608 : Int) = (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375 : Int) * 1 * 4193171623685015774586230021701875287049646487145899368543019450776236278385732006792892365825784941263362511542400246257578264314611151651695117148897673216 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2)))) = N3.frac (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375) (2096585811842507887293115010850937643524823243572949684271509725388118139192866003396446182912892470631681255771200123128789132157305575825847558574448836608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G027082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G027082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G027082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G027082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133678563887 : Int) * 549755813888 - (566839281943 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G027082P01LogUp - q11EdgeS000G027082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133678563886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566839281943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1133678563886 : Int) = (1 : Int) * 1099511627776 * (566839281943 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G027082P01LogUp - q11EdgeS000G027082P01LogDown) / q11EdgeS000G027082P01LogDown) = N3.frac (1) (1133678563886) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2096585811842507887293115010850937643524823243572949684271509725388118139192866003396446182912892470631681255771200123128789132157305575825847558574448836608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4892033560965851737017268358652187834891254235003549263300189359238942324783354007925041093463415764807256263466133620633841308367046343593644303340380618752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7926615845152494171755751313211720410644544763007898647722546979209142815886051931853823525166255887795524928425106898491997360003720 : Int) * 2096585811842507887293115010850937643524823243572949684271509725388118139192866003396446182912892470631681255771200123128789132157305575825847558574448836608 - (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375 : Int) * 259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587) * (4892033560965851737017268358652187834891254235003549263300189359238942324783354007925041093463415764807256263466133620633841308367046343593644303340380618752 : Int) = (149704080110256239886597062395667159163322516862377582237011315884774007518786124569262076528540204436921869356517247500974127853123636228608187932857564245 : Int) * 259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 * 2096585811842507887293115010850937643524823243572949684271509725388118139192866003396446182912892470631681255771200123128789132157305575825847558574448836608 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))))) = N3.frac (149704080110256239886597062395667159163322516862377582237011315884774007518786124569262076528540204436921869356517247500974127853123636228608187932857564245) (4892033560965851737017268358652187834891254235003549263300189359238942324783354007925041093463415764807256263466133620633841308367046343593644303340380618752) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G027082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4892033560965851737017268358652187834891254235003549263300189359238942324783354007925041093463415764807256263466133620633841308367046343593644303340380618752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2332703381045270794399866275144666593022944562436842567110151939029189264671017650568504854900081522372844821675364313427849439795993015095541145010176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((149704080110256239886597062395667159163322516862377582237011315884774007518786124569262076528540204436921869356517247500974127853123636228608187932857564245 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4892033560965851737017268358652187834891254235003549263300189359238942324783354007925041093463415764807256263466133620633841308367046343593644303340380618752) * (2332703381045270794399866275144666593022944562436842567110151939029189264671017650568504854900081522372844821675364313427849439795993015095541145010176000000000000000000000 : Int) = (3305198011439549993255893601947696134495222839717047609455474310013478999785766154771998778382480028137174810249196029862765734191105998211299500102805941854164840314520409 : Int) * 4892033560965851737017268358652187834891254235003549263300189359238942324783354007925041093463415764807256263466133620633841308367046343593644303340380618752 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))))) + ((q11EdgeS000G027082P01LogK : Rat) * L2.lo)) = N3.frac (3305198011439549993255893601947696134495222839717047609455474310013478999785766154771998778382480028137174810249196029862765734191105998211299500102805941854164840314520409) (2332703381045270794399866275144666593022944562436842567110151939029189264671017650568504854900081522372844821675364313427849439795993015095541145010176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2096585811842507887293115010850937643524823243572949684271509725388118139192866003396446182912892470631681255771200123128789132157305575825847558574448836608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7926615845152494171755751313211720410644544763007898647722546979209142815886051931853823525166255887795524928425106898491997360003720 : Int) * 2096585811842507887293115010850937643524823243572949684271509725388118139192866003396446182912892470631681255771200123128789132157305575825847558574448836608 + (10555735971370358039151762799283504097551387709526595321182956016741533925940944466258490865879344579662096754139165168135657958984375 : Int) * 259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587) * (14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256 : Int) = (449112240330768719659938967490600662502515675266322715768399667082255394890854935092020611060583786533293226941674053327037652913928856998178463009998473985 : Int) * 259026144850631003009969324912556916188070009390682013617477132461824878666123836061754357034126635192693494124215447897897283614794587 * 2096585811842507887293115010850937643524823243572949684271509725388118139192866003396446182912892470631681255771200123128789132157305575825847558574448836608 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))))) = N3.frac (449112240330768719659938967490600662502515675266322715768399667082255394890854935092020611060583786533293226941674053327037652913928856998178463009998473985) (14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133678563886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((449112240330768719659938967490600662502515675266322715768399667082255394890854935092020611060583786533293226941674053327037652913928856998178463009998473985 : Int) * 1133678563886 + (1 : Int) * 14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256) * (14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256 : Int) = (449112240343714276849087115422428977411171733619967791267354048296771653077925746115731679906795282095150174770912060197326799216526218805221714360373185281 : Int) * 14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256 * 1133678563886 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))))) + ((q11EdgeS000G027082P01LogUp - q11EdgeS000G027082P01LogDown) / q11EdgeS000G027082P01LogDown)) = N3.frac (449112240343714276849087115422428977411171733619967791267354048296771653077925746115731679906795282095150174770912060197326799216526218805221714360373185281) (14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G027082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6998110143135812383199598825433999779068833687310527701330455817087567794013052951705514564700244567118534465026092940283548319387979045286623435030528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((449112240343714276849087115422428977411171733619967791267354048296771653077925746115731679906795282095150174770912060197326799216526218805221714360373185281 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256) * (6998110143135812383199598825433999779068833687310527701330455817087567794013052951705514564700244567118534465026092940283548319387979045286623435030528000000000000000000000 : Int) = (9915594034324822902483176930874188967652361154298594310932144263569180231179011200714397168406009226196161316038754782457125000099654717886767247262383380089568317130028533 : Int) * 14676100682897555211051805075956563504673762705010647789900568077716826974350062023775123280390247294421768790398400861901523925101139030780932910021141856256 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))))) + ((q11EdgeS000G027082P01LogUp - q11EdgeS000G027082P01LogDown) / q11EdgeS000G027082P01LogDown)) + ((q11EdgeS000G027082P01LogK : Rat) * L2.hi)) = N3.frac (9915594034324822902483176930874188967652361154298594310932144263569180231179011200714397168406009226196161316038754782457125000099654717886767247262383380089568317130028533) (6998110143135812383199598825433999779068833687310527701330455817087567794013052951705514564700244567118534465026092940283548319387979045286623435030528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2332703381045270794399866275144666593022944562436842567110151939029189264671017650568504854900081522372844821675364313427849439795993015095541145010176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557893590419 : Int) * 2332703381045270794399866275144666593022944562436842567110151939029189264671017650568504854900081522372844821675364313427849439795993015095541145010176000000000000000000000 ≤ (3305198011439549993255893601947696134495222839717047609455474310013478999785766154771998778382480028137174810249196029862765734191105998211299500102805941854164840314520409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740295041989366624378803608666129370818573528190522238272310774217941613958762043483467671684661007992349903751041224281353578425397036645825542013847179245442708363280384 rfl
  have hInt114 : (3305198011439549993255893601947696134495222839717047609455474310013478999785766154771998778382480028137174810249196029862765734191105998211299500102805941854164840314520409 : Int) * 1099511627776 < ((1557893590419 : Int)+1) * 2332703381045270794399866275144666593022944562436842567110151939029189264671017650568504854900081522372844821675364313427849439795993015095541145010176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1592408339055904170021062666478537222204371034246320328837841164811247650712255607085037183215420514380494917924323089146495861370595978449715602996328820754557291636719615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))))) + ((q11EdgeS000G027082P01LogK : Rat) * L2.lo))) = N3.frac (1557893590419) 1099511627776 := root129_rdn_cert (1557893590419 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6998110143135812383199598825433999779068833687310527701330455817087567794013052951705514564700244567118534465026092940283548319387979045286623435030528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557893590421 : Int)-1) * 6998110143135812383199598825433999779068833687310527701330455817087567794013052951705514564700244567118534465026092940283548319387979045286623435030528000000000000000000000 < (9915594034324822902483176930874188967652361154298594310932144263569180231179011200714397168406009226196161316038754782457125000099654717886767247262383380089568317130028533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2009975285882878062302611932236544606632136271081787341284353409400549665540136998189003834623177832439797436586533639779949229935957689682961787308409044794656968155332607 rfl
  have hInt118 : (9915594034324822902483176930874188967652361154298594310932144263569180231179011200714397168406009226196161316038754782457125000099654717886767247262383380089568317130028533 : Int) * 1099511627776 ≤ (1557893590421 : Int) * 6998110143135812383199598825433999779068833687310527701330455817087567794013052951705514564700244567118534465026092940283548319387979045286623435030528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4988134857252934320896986893197455172436697416228740360046102407687018128472915953516510730077066734678737028439559300503599089452021355603661647722118955205343031844667392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))))) + ((q11EdgeS000G027082P01LogUp - q11EdgeS000G027082P01LogDown) / q11EdgeS000G027082P01LogDown)) + ((q11EdgeS000G027082P01LogK : Rat) * L2.hi))) = N3.frac (1557893590421) 1099511627776 := root129_rup_cert (1557893590421 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G027082P01LogPositive.lo = N3.frac (1557893590419) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G027082P01LogPositive.hi = N3.frac (1557893590421) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557893590419 : Int) * 1099511627776 = (1557893590419 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))))) + ((q11EdgeS000G027082P01LogK : Rat) * L2.lo))) = q11EdgeS000G027082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557893590421 : Int) * 1099511627776 = (1557893590421 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P01LogY * q11EdgeS000G027082P01LogP6) / ((1 : Rat) - (q11EdgeS000G027082P01LogY ^ 2))))) + ((q11EdgeS000G027082P01LogUp - q11EdgeS000G027082P01LogDown) / q11EdgeS000G027082P01LogDown)) + ((q11EdgeS000G027082P01LogK : Rat) * L2.hi))) = q11EdgeS000G027082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G027082P01LogValue : QI := ⟨((1557893590419 : Rat) / 1099511627776), ((1557893590421 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P01LogValue_exact : logI q11EdgeS000G027082P01LogArgument = q11EdgeS000G027082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082P01LogArgument q11EdgeS000G027082P01LogK q11EdgeS000G027082P01LogPositive q11EdgeS000G027082P01LogValue q11EdgeS000G027082P01LogK_exact q11EdgeS000G027082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P01LogArgument = N3.frac (100780521255372553353212288993428677470209) (24435796552792613261029722668406006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24435796552792613261029722668406006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24435796552792613261029722668406006249999 rfl
  have hInt7 : (0 : Int) * 24435796552792613261029722668406006250000 < (100780521255372553353212288993428677470209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100780521255372553353212288993428677470208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P01LogPositive.lo = N3.frac (1557893590419) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G027082P01LogPositive.hi = N3.frac (1557893590421) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082P01LogValue.lo = N3.frac (1557893590419) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G027082P01LogValue.hi = N3.frac (1557893590421) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1557893590419 : Int) * 1099511627776 = (1557893590419 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G027082P01LogPositive.lo = q11EdgeS000G027082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1557893590421 : Int) * 1099511627776 = (1557893590421 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082P01LogPositive.hi = q11EdgeS000G027082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082P01AtanMagnitude : Rat := ((317369731007253122047 : Rat) / 7548184931250000000)
def q11EdgeS000G027082P01AtanReduced : Rat := ((7548184931250000000 : Rat) / 317369731007253122047)
def q11EdgeS000G027082P01AtanRatio : Rat := ((7548184931250000000 : Rat) / 317369731007253122047)
def q11EdgeS000G027082P01AtanDown : Rat := ((26150310787 : Rat) / 1099511627776)
def q11EdgeS000G027082P01AtanUp : Rat := ((6537577697 : Rat) / 274877906944)
def q11EdgeS000G027082P01AtanIndex : Nat := 0
theorem q11EdgeS000G027082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082P01AtanArgument = q11EdgeS000G027082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082P01AtanArgument = N3.frac (317369731007253122047) (7548184931250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7548184931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548184931249999999 rfl
  have hInt5 : (0 : Int) * 7548184931250000000 ≤ (317369731007253122047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317369731007253122047 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082P01AtanMagnitude = N3.frac (317369731007253122047) (7548184931250000000) := rfl
  have hInt8 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317369731007253122047 : Int) * 7548184931250000000 = (317369731007253122047 : Int) * 7548184931250000000 := rfl
  have hBridge11 : q11EdgeS000G027082P01AtanArgument = q11EdgeS000G027082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082P01AtanMagnitude = q11EdgeS000G027082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G027082P01AtanMagnitude = N3.frac (317369731007253122047) (7548184931250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7548184931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548184931249999999 rfl
  have hInt5 : (1 : Int) * 7548184931250000000 < (317369731007253122047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309821546076003122046 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7548184931250000000 * (317369731007253122047 : Int) = (7548184931250000000 : Int) * 1 * (317369731007253122047 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082P01AtanMagnitude) = N3.frac (7548184931250000000) (317369731007253122047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082P01AtanReduced = N3.frac (7548184931250000000) (317369731007253122047) := rfl
  have hInt14 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7548184931250000000 : Int) * 317369731007253122047 = (7548184931250000000 : Int) * 317369731007253122047 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082P01AtanMagnitude) = q11EdgeS000G027082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082P01AtanIndex_exact : atIdx q11EdgeS000G027082P01AtanReduced = q11EdgeS000G027082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G027082P01AtanReduced = N3.frac (7548184931250000000) (317369731007253122047) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317369731007253122047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317369731007253122046 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7548184931250000000 : Int) * 8 < (1 : Int) * 317369731007253122047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256984251557253122046 rfl
  have hBridge13 : q11EdgeS000G027082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082P01AtanIndex]
theorem q11EdgeS000G027082P01AtanRatio_exact : (q11EdgeS000G027082P01AtanReduced - (q11EdgeS000G027082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082P01AtanReduced * ((q11EdgeS000G027082P01AtanIndex : Rat) / 4)) = q11EdgeS000G027082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G027082P01AtanReduced = N3.frac (7548184931250000000) (317369731007253122047) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7548184931250000000 : Int) * 1 - (0 : Int) * 317369731007253122047) * (317369731007253122047 : Int) = (7548184931250000000 : Int) * 317369731007253122047 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082P01AtanReduced - ((q11EdgeS000G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (7548184931250000000) (317369731007253122047) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7548184931250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317369731007253122047 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082P01AtanReduced * ((q11EdgeS000G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082P01AtanReduced * ((q11EdgeS000G027082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7548184931250000000 : Int) * 1 * (317369731007253122047 : Int) = (7548184931250000000 : Int) * 317369731007253122047 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P01AtanReduced - ((q11EdgeS000G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P01AtanReduced * ((q11EdgeS000G027082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7548184931250000000) (317369731007253122047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082P01AtanRatio = N3.frac (7548184931250000000) (317369731007253122047) := rfl
  have hInt35 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317369731007253122047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7548184931250000000 : Int) * 317369731007253122047 = (7548184931250000000 : Int) * 317369731007253122047 := rfl
  have hBridge38 : ((q11EdgeS000G027082P01AtanReduced - ((q11EdgeS000G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P01AtanReduced * ((q11EdgeS000G027082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082P01AtanDown_exact : rdn q11EdgeS000G027082P01AtanRatio = q11EdgeS000G027082P01AtanDown := by
  have hBridge1 : q11EdgeS000G027082P01AtanRatio = N3.frac (7548184931250000000) (317369731007253122047) := rfl
  have hInt2 : 0 < (317369731007253122047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26150310787 : Int) * 317369731007253122047 ≤ (7548184931250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 286702457694908379011 rfl
  have hInt4 : (7548184931250000000 : Int) * 1099511627776 < ((26150310787 : Int)+1) * 317369731007253122047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30667273312344743035 rfl
  have hBridge5 : (rdn q11EdgeS000G027082P01AtanRatio) = N3.frac (26150310787) 1099511627776 := root129_rdn_cert (26150310787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26150310787 : Int) * 1099511627776 = (26150310787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082P01AtanRatio) = q11EdgeS000G027082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082P01AtanUp_exact : rup q11EdgeS000G027082P01AtanRatio = q11EdgeS000G027082P01AtanUp := by
  have hBridge1 : q11EdgeS000G027082P01AtanRatio = N3.frac (7548184931250000000) (317369731007253122047) := rfl
  have hInt2 : 0 < (317369731007253122047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26150310788 : Int)-1) * 317369731007253122047 < (7548184931250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286702457694908379010 rfl
  have hInt4 : (7548184931250000000 : Int) * 1099511627776 ≤ (26150310788 : Int) * 317369731007253122047 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30667273312344743036 rfl
  have hBridge5 : (rup q11EdgeS000G027082P01AtanRatio) = N3.frac (26150310788) 1099511627776 := root129_rup_cert (26150310788 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P01AtanUp = N3.frac (6537577697) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26150310788 : Int) * 274877906944 = (6537577697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082P01AtanRatio) = q11EdgeS000G027082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082P01AtanH0 : Rat := ((8945809325250041103322220999167797756389174060585762801062203179083770986228184202101241811864794656234638339240826580089613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G027082P01AtanH1 : Rat := ((2466228055370063611414716385106269058214071258928973406167479312015974011369127041878138429136307483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G027082P01AtanH2 : Rat := ((1223930514873049723214668758284729550381441355342297309194576460815397014013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G027082P01AtanH3 : Rat := ((144625034861653724679009123858178420001382859332079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G027082P01AtanH4 : Rat := ((13292029466972610724733615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G027082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P01AtanP1 : Rat := ((683838754256688559369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082P01AtanP2 : Rat := ((467635441823339685275792988962932637678161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082P01AtanP3 : Rat := ((319787237982748766369269298348116770921732767358392396163240409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082P01AtanP4 : Rat := ((218682906449310115311381559386820123739800712533422701941772073775956489541016341921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082P01AtanP5 : Rat := ((149543846323528193629230700112857878768426716035875725358538771107099113506448502523204607277787812007849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082P01AtanP6 : Rat := ((102263877576635195290569439055666503335800734648793781029929946957171076493167227585301370932170501375192464637707359130487281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082P01AtanH6_exact : hsum (-q11EdgeS000G027082P01AtanDown ^ 2) 6 0 = q11EdgeS000G027082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge8 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (-683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082P01AtanH5_exact : hsum (-q11EdgeS000G027082P01AtanDown ^ 2) 5 1 = q11EdgeS000G027082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge8 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (-683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-683838754256688559369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH6)) = q11EdgeS000G027082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P01AtanDown ^ 2) 5 0 q11EdgeS000G027082P01AtanH6 q11EdgeS000G027082P01AtanH5 q11EdgeS000G027082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4cab76030891d42b : q11EdgeS000G027082P01AtanH4 = N3.frac (13292029466972610724733615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanH4_exact : hsum (-q11EdgeS000G027082P01AtanDown ^ 2) 4 2 = q11EdgeS000G027082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge8 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (-683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P01AtanH4 = N3.frac (13292029466972610724733615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4cab76030891d42b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-683838754256688559369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-683838754256688559369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH5) = N3.frac (-683838754256688559369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-683838754256688559369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292029466972610724733615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH5)) = N3.frac (13292029466972610724733615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292029466972610724733615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292029466972610724733615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH5)) = q11EdgeS000G027082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P01AtanDown ^ 2) 4 1 q11EdgeS000G027082P01AtanH5 q11EdgeS000G027082P01AtanH4 q11EdgeS000G027082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f4c56ff7650c4bc : q11EdgeS000G027082P01AtanH3 = N3.frac (144625034861653724679009123858178420001382859332079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanH3_exact : hsum (-q11EdgeS000G027082P01AtanDown ^ 2) 3 3 = q11EdgeS000G027082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge8 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (-683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P01AtanH3 = N3.frac (144625034861653724679009123858178420001382859332079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f4c56ff7650c4bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P01AtanH4 = N3.frac (13292029466972610724733615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4cab76030891d42b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-683838754256688559369 : Int) * (13292029466972610724733615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9089604872237746165096368676228420650637488935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH4) = N3.frac (-9089604872237746165096368676228420650637488935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9089604872237746165096368676228420650637488935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144625034861653724679009123858178420001382859332079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH4)) = N3.frac (144625034861653724679009123858178420001382859332079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144625034861653724679009123858178420001382859332079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144625034861653724679009123858178420001382859332079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH4)) = q11EdgeS000G027082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P01AtanDown ^ 2) 3 2 q11EdgeS000G027082P01AtanH4 q11EdgeS000G027082P01AtanH3 q11EdgeS000G027082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_df5ee91c457a075e : q11EdgeS000G027082P01AtanH2 = N3.frac (1223930514873049723214668758284729550381441355342297309194576460815397014013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanH2_exact : hsum (-q11EdgeS000G027082P01AtanDown ^ 2) 2 4 = q11EdgeS000G027082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge8 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (-683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P01AtanH2 = N3.frac (1223930514873049723214668758284729550381441355342297309194576460815397014013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df5ee91c457a075e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P01AtanH3 = N3.frac (144625034861653724679009123858178420001382859332079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f4c56ff7650c4bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-683838754256688559369 : Int) * (144625034861653724679009123858178420001382859332079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-98900203674123437311281946022596217400997038501325756739327336077698151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH3) = N3.frac (-98900203674123437311281946022596217400997038501325756739327336077698151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-98900203674123437311281946022596217400997038501325756739327336077698151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223930514873049723214668758284729550381441355342297309194576460815397014013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH3)) = N3.frac (1223930514873049723214668758284729550381441355342297309194576460815397014013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223930514873049723214668758284729550381441355342297309194576460815397014013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223930514873049723214668758284729550381441355342297309194576460815397014013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH3)) = q11EdgeS000G027082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P01AtanDown ^ 2) 2 3 q11EdgeS000G027082P01AtanH3 q11EdgeS000G027082P01AtanH2 q11EdgeS000G027082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b5b737dc90eef8c3 : q11EdgeS000G027082P01AtanH1 = N3.frac (2466228055370063611414716385106269058214071258928973406167479312015974011369127041878138429136307483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanH1_exact : hsum (-q11EdgeS000G027082P01AtanDown ^ 2) 1 5 = q11EdgeS000G027082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge8 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (-683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P01AtanH1 = N3.frac (2466228055370063611414716385106269058214071258928973406167479312015974011369127041878138429136307483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b5b737dc90eef8c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P01AtanH2 = N3.frac (1223930514873049723214668758284729550381441355342297309194576460815397014013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df5ee91c457a075e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-683838754256688559369 : Int) * (1223930514873049723214668758284729550381441355342297309194576460815397014013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-836971118587533751533685519563634152052464392960543121353745018689771907512793398382781275437797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH2) = N3.frac (-836971118587533751533685519563634152052464392960543121353745018689771907512793398382781275437797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-836971118587533751533685519563634152052464392960543121353745018689771907512793398382781275437797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466228055370063611414716385106269058214071258928973406167479312015974011369127041878138429136307483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH2)) = N3.frac (2466228055370063611414716385106269058214071258928973406167479312015974011369127041878138429136307483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466228055370063611414716385106269058214071258928973406167479312015974011369127041878138429136307483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466228055370063611414716385106269058214071258928973406167479312015974011369127041878138429136307483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH2)) = q11EdgeS000G027082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P01AtanDown ^ 2) 1 4 q11EdgeS000G027082P01AtanH2 q11EdgeS000G027082P01AtanH1 q11EdgeS000G027082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7e054dee168ec20f : q11EdgeS000G027082P01AtanH0 = N3.frac (8945809325250041103322220999167797756389174060585762801062203179083770986228184202101241811864794656234638339240826580089613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanH0_exact : hsum (-q11EdgeS000G027082P01AtanDown ^ 2) 0 6 = q11EdgeS000G027082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge8 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (-683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P01AtanH0 = N3.frac (8945809325250041103322220999167797756389174060585762801062203179083770986228184202101241811864794656234638339240826580089613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e054dee168ec20f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P01AtanH1 = N3.frac (2466228055370063611414716385106269058214071258928973406167479312015974011369127041878138429136307483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b5b737dc90eef8c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-683838754256688559369 : Int) * (2466228055370063611414716385106269058214071258928973406167479312015974011369127041878138429136307483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1686502321097159835538931822638388163256511567496670896031491329573024060170537290479337250882929690766151644743484458227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH1) = N3.frac (-1686502321097159835538931822638388163256511567496670896031491329573024060170537290479337250882929690766151644743484458227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1686502321097159835538931822638388163256511567496670896031491329573024060170537290479337250882929690766151644743484458227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945809325250041103322220999167797756389174060585762801062203179083770986228184202101241811864794656234638339240826580089613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH1)) = N3.frac (8945809325250041103322220999167797756389174060585762801062203179083770986228184202101241811864794656234638339240826580089613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945809325250041103322220999167797756389174060585762801062203179083770986228184202101241811864794656234638339240826580089613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945809325250041103322220999167797756389174060585762801062203179083770986228184202101241811864794656234638339240826580089613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P01AtanDown ^ 2)) * q11EdgeS000G027082P01AtanH1)) = q11EdgeS000G027082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P01AtanDown ^ 2) 0 5 q11EdgeS000G027082P01AtanH1 q11EdgeS000G027082P01AtanH0 q11EdgeS000G027082P01AtanH1_exact hBridge33
theorem q11EdgeS000G027082P01AtanP0_exact : (q11EdgeS000G027082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa0f703258127bc5 : q11EdgeS000G027082P01AtanP1 = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanP1_exact : (q11EdgeS000G027082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G027082P01AtanP1 = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa0f703258127bc5
  have hBridge2 : q11EdgeS000G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge10 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (683838754256688559369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P01AtanP0 * (q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (683838754256688559369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (683838754256688559369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P01AtanP0 * (q11EdgeS000G027082P01AtanDown ^ 2)) = q11EdgeS000G027082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01AtanDown ^ 2) 0 q11EdgeS000G027082P01AtanP0 q11EdgeS000G027082P01AtanP1 q11EdgeS000G027082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5231390f12ccdf0c : q11EdgeS000G027082P01AtanP2 = N3.frac (467635441823339685275792988962932637678161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanP2_exact : (q11EdgeS000G027082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G027082P01AtanP2 = N3.frac (467635441823339685275792988962932637678161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5231390f12ccdf0c
  have hBridge2 : q11EdgeS000G027082P01AtanP1 = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa0f703258127bc5
  have hBridge3 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge10 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (683838754256688559369 : Int) * (683838754256688559369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (467635441823339685275792988962932637678161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P01AtanP1 * (q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (467635441823339685275792988962932637678161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (467635441823339685275792988962932637678161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (467635441823339685275792988962932637678161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P01AtanP1 * (q11EdgeS000G027082P01AtanDown ^ 2)) = q11EdgeS000G027082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01AtanDown ^ 2) 1 q11EdgeS000G027082P01AtanP1 q11EdgeS000G027082P01AtanP2 q11EdgeS000G027082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_393554313425dd0f : q11EdgeS000G027082P01AtanP3 = N3.frac (319787237982748766369269298348116770921732767358392396163240409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanP3_exact : (q11EdgeS000G027082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G027082P01AtanP3 = N3.frac (319787237982748766369269298348116770921732767358392396163240409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_393554313425dd0f
  have hBridge2 : q11EdgeS000G027082P01AtanP2 = N3.frac (467635441823339685275792988962932637678161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5231390f12ccdf0c
  have hBridge3 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge10 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (467635441823339685275792988962932637678161 : Int) * (683838754256688559369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (319787237982748766369269298348116770921732767358392396163240409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P01AtanP2 * (q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (319787237982748766369269298348116770921732767358392396163240409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (319787237982748766369269298348116770921732767358392396163240409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (319787237982748766369269298348116770921732767358392396163240409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P01AtanP2 * (q11EdgeS000G027082P01AtanDown ^ 2)) = q11EdgeS000G027082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01AtanDown ^ 2) 2 q11EdgeS000G027082P01AtanP2 q11EdgeS000G027082P01AtanP3 q11EdgeS000G027082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73eefc3f1dd41b53 : q11EdgeS000G027082P01AtanP4 = N3.frac (218682906449310115311381559386820123739800712533422701941772073775956489541016341921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanP4_exact : (q11EdgeS000G027082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G027082P01AtanP4 = N3.frac (218682906449310115311381559386820123739800712533422701941772073775956489541016341921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73eefc3f1dd41b53
  have hBridge2 : q11EdgeS000G027082P01AtanP3 = N3.frac (319787237982748766369269298348116770921732767358392396163240409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_393554313425dd0f
  have hBridge3 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge10 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (319787237982748766369269298348116770921732767358392396163240409 : Int) * (683838754256688559369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (218682906449310115311381559386820123739800712533422701941772073775956489541016341921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P01AtanP3 * (q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (218682906449310115311381559386820123739800712533422701941772073775956489541016341921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218682906449310115311381559386820123739800712533422701941772073775956489541016341921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (218682906449310115311381559386820123739800712533422701941772073775956489541016341921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P01AtanP3 * (q11EdgeS000G027082P01AtanDown ^ 2)) = q11EdgeS000G027082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01AtanDown ^ 2) 3 q11EdgeS000G027082P01AtanP3 q11EdgeS000G027082P01AtanP4 q11EdgeS000G027082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c19eda0d252a3596 : q11EdgeS000G027082P01AtanP5 = N3.frac (149543846323528193629230700112857878768426716035875725358538771107099113506448502523204607277787812007849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanP5_exact : (q11EdgeS000G027082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G027082P01AtanP5 = N3.frac (149543846323528193629230700112857878768426716035875725358538771107099113506448502523204607277787812007849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c19eda0d252a3596
  have hBridge2 : q11EdgeS000G027082P01AtanP4 = N3.frac (218682906449310115311381559386820123739800712533422701941772073775956489541016341921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73eefc3f1dd41b53
  have hBridge3 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge10 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218682906449310115311381559386820123739800712533422701941772073775956489541016341921 : Int) * (683838754256688559369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (149543846323528193629230700112857878768426716035875725358538771107099113506448502523204607277787812007849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P01AtanP4 * (q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (149543846323528193629230700112857878768426716035875725358538771107099113506448502523204607277787812007849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149543846323528193629230700112857878768426716035875725358538771107099113506448502523204607277787812007849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (149543846323528193629230700112857878768426716035875725358538771107099113506448502523204607277787812007849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P01AtanP4 * (q11EdgeS000G027082P01AtanDown ^ 2)) = q11EdgeS000G027082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01AtanDown ^ 2) 4 q11EdgeS000G027082P01AtanP4 q11EdgeS000G027082P01AtanP5 q11EdgeS000G027082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_789c4cad42debac3 : q11EdgeS000G027082P01AtanP6 = N3.frac (102263877576635195290569439055666503335800734648793781029929946957171076493167227585301370932170501375192464637707359130487281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanP6_exact : (q11EdgeS000G027082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G027082P01AtanP6 = N3.frac (102263877576635195290569439055666503335800734648793781029929946957171076493167227585301370932170501375192464637707359130487281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_789c4cad42debac3
  have hBridge2 : q11EdgeS000G027082P01AtanP5 = N3.frac (149543846323528193629230700112857878768426716035875725358538771107099113506448502523204607277787812007849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c19eda0d252a3596
  have hBridge3 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26150310787 : Int) * (26150310787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (683838754256688559369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P01AtanDown ^ 2) = (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanDown) := pow_two q11EdgeS000G027082P01AtanDown
  have hBridge10 : (q11EdgeS000G027082P01AtanDown ^ 2) = N3.frac (683838754256688559369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149543846323528193629230700112857878768426716035875725358538771107099113506448502523204607277787812007849 : Int) * (683838754256688559369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (102263877576635195290569439055666503335800734648793781029929946957171076493167227585301370932170501375192464637707359130487281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P01AtanP5 * (q11EdgeS000G027082P01AtanDown ^ 2)) = N3.frac (102263877576635195290569439055666503335800734648793781029929946957171076493167227585301370932170501375192464637707359130487281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102263877576635195290569439055666503335800734648793781029929946957171076493167227585301370932170501375192464637707359130487281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (102263877576635195290569439055666503335800734648793781029929946957171076493167227585301370932170501375192464637707359130487281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P01AtanP5 * (q11EdgeS000G027082P01AtanDown ^ 2)) = q11EdgeS000G027082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P01AtanDown ^ 2) 5 q11EdgeS000G027082P01AtanP5 q11EdgeS000G027082P01AtanP6 q11EdgeS000G027082P01AtanP5_exact hBridge19
def q11EdgeS000G027082P01AtanSeries : QI := ⟨((3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Rat) / (45045 * 2 ^ 520)), ((3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082P01AtanShifted : QI := ⟨((3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Rat) / (45045 * 2 ^ 520)), ((3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082P01AtanPositive : QI := ⟨((4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G027082P01AtanValue : QI := ⟨((850481722215 : Rat) / 549755813888), ((106310215277 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_37560006b3720505 : q11EdgeS000G027082P01AtanSeries.lo = N3.frac (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1121c7a0c1b365c : q11EdgeS000G027082P01AtanSeries.hi = N3.frac (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanSeries_exact : atser q11EdgeS000G027082P01AtanRatio = q11EdgeS000G027082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082P01AtanRatio q11EdgeS000G027082P01AtanDown q11EdgeS000G027082P01AtanUp q11EdgeS000G027082P01AtanH0 q11EdgeS000G027082P01AtanP6 q11EdgeS000G027082P01AtanSeries
    q11EdgeS000G027082P01AtanDown_exact q11EdgeS000G027082P01AtanUp_exact q11EdgeS000G027082P01AtanH0_exact q11EdgeS000G027082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P01AtanDown = N3.frac (26150310787) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082P01AtanUp = N3.frac (6537577697) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G027082P01AtanH0 = N3.frac (8945809325250041103322220999167797756389174060585762801062203179083770986228184202101241811864794656234638339240826580089613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e054dee168ec20f
  have hBridge7 : q11EdgeS000G027082P01AtanP6 = N3.frac (102263877576635195290569439055666503335800734648793781029929946957171076493167227585301370932170501375192464637707359130487281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_789c4cad42debac3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26150310787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26150310787 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26150310787 : Int) * (8945809325250041103322220999167797756389174060585762801062203179083770986228184202101241811864794656234638339240826580089613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (233935694096531341336400457331335579691938216606556464515240266851980029197800513783631091818903364284472619765693152708113726260555431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanH0) = N3.frac (233935694096531341336400457331335579691938216606556464515240266851980029197800513783631091818903364284472619765693152708113726260555431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26150310787 : Int) * (102263877576635195290569439055666503335800734648793781029929946957171076493167227585301370932170501375192464637707359130487281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2674232180912730766570829601509934855656761434568876668605493061768448628623673083318790402933426507434893842216554800419264484900600147 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanP6) = N3.frac (2674232180912730766570829601509934855656761434568876668605493061768448628623673083318790402933426507434893842216554800419264484900600147) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2674232180912730766570829601509934855656761434568876668605493061768448628623673083318790402933426507434893842216554800419264484900600147 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2674232180912730766570829601509934855656761434568876668605493061768448628623673083318790402933426507434893842216554800419264484900600147 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanP6) / (13 : Rat)) = N3.frac (2674232180912730766570829601509934855656761434568876668605493061768448628623673083318790402933426507434893842216554800419264484900600147) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((233935694096531341336400457331335579691938216606556464515240266851980029197800513783631091818903364284472619765693152708113726260555431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2674232180912730766570829601509934855656761434568876668605493061768448628623673083318790402933426507434893842216554800419264484900600147 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanH0) - ((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanP6) / (13 : Rat))) = N3.frac (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((233935694096531341336400457331335579691938216606556464515240266851980029197800513783631091818903364284472619765693152708113726260555431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2674232180912730766570829601509934855656761434568876668605493061768448628623673083318790402933426507434893842216554800419264484900600147 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3676541709395962153264138015558442887054692708530125827648572869642574464721174613909938958152728356768220579119076021831817120591494622192000365642914398053483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanH0) + ((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanP6) / (13 : Rat))) = N3.frac (3676541709395962153264138015558442887054692708530125827648572869642574464721174613909938958152728356768220579119076021831817120591494622192000365642914398053483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6537577697 : Int) * 1099511627776 - (26150310787 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082P01AtanUp - q11EdgeS000G027082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3676541709395962153264138015558442887054692708530125827648572869642574464721174613909938958152728356768220579119076021831817120591494622192000365642914398053483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanH0) + ((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P01AtanUp - q11EdgeS000G027082P01AtanDown)) = N3.frac (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082P01AtanSeries.lo = N3.frac (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37560006b3720505
  have hBridge52 : q11EdgeS000G027082P01AtanSeries.hi = N3.frac (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1121c7a0c1b365c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanH0) - ((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanP6) / (13 : Rat))) = q11EdgeS000G027082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanH0) + ((q11EdgeS000G027082P01AtanDown * q11EdgeS000G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P01AtanUp - q11EdgeS000G027082P01AtanDown)) = q11EdgeS000G027082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_952e1aab6e623e70 : q11EdgeS000G027082P01AtanShifted.lo = N3.frac (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a7d8b1837211f65 : q11EdgeS000G027082P01AtanShifted.hi = N3.frac (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanShifted_exact : atanS q11EdgeS000G027082P01AtanReduced = q11EdgeS000G027082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082P01AtanReduced q11EdgeS000G027082P01AtanRatio q11EdgeS000G027082P01AtanIndex q11EdgeS000G027082P01AtanSeries q11EdgeS000G027082P01AtanShifted
    q11EdgeS000G027082P01AtanIndex_exact q11EdgeS000G027082P01AtanRatio_exact q11EdgeS000G027082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P01AtanSeries.lo = N3.frac (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37560006b3720505
  have hBridge5 : q11EdgeS000G027082P01AtanSeries.hi = N3.frac (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1121c7a0c1b365c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082P01AtanSeries.lo) = N3.frac (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082P01AtanSeries.hi) = N3.frac (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082P01AtanShifted.lo = N3.frac (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_952e1aab6e623e70
  have hBridge17 : q11EdgeS000G027082P01AtanShifted.hi = N3.frac (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a7d8b1837211f65
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082P01AtanSeries.lo) = q11EdgeS000G027082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082P01AtanSeries.hi) = q11EdgeS000G027082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ab4ee472558197fb : q11EdgeS000G027082P01AtanPositive.lo = N3.frac (4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67f21a6daf53377c : q11EdgeS000G027082P01AtanPositive.hi = N3.frac (4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P01AtanPositive_exact : atanP q11EdgeS000G027082P01AtanMagnitude = q11EdgeS000G027082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082P01AtanMagnitude q11EdgeS000G027082P01AtanReduced q11EdgeS000G027082P01AtanShifted q11EdgeS000G027082P01AtanPositive
    q11EdgeS000G027082P01AtanReduced_exact q11EdgeS000G027082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P01AtanMagnitude = N3.frac (317369731007253122047) (7548184931250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7548184931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548184931249999999 rfl
  have hInt7 : (1 : Int) * 7548184931250000000 < (317369731007253122047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309821546076003122046 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082P01AtanShifted.lo = N3.frac (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_952e1aab6e623e70
  have hBridge24 : q11EdgeS000G027082P01AtanShifted.hi = N3.frac (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a7d8b1837211f65
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3676541709536581316713121885621026934270725884772571430984916495133025189967499483885075300511047545180715574959970425944180881919820076256473906454536239031403 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P01AtanShifted.hi) = N3.frac (4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3676541709395962153245605586544717662842356859391661979098871512901012149407738546991883609156366302300821361626747376135293306264933897425094862762553239034773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P01AtanShifted.lo) = N3.frac (4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082P01AtanPositive.lo = N3.frac (4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab4ee472558197fb
  have hBridge46 : q11EdgeS000G027082P01AtanPositive.hi = N3.frac (4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f21a6daf53377c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P01AtanShifted.hi) = q11EdgeS000G027082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P01AtanShifted.lo) = q11EdgeS000G027082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082P01AtanValue_exact : atanI q11EdgeS000G027082P01AtanArgument = q11EdgeS000G027082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082P01AtanArgument q11EdgeS000G027082P01AtanMagnitude q11EdgeS000G027082P01AtanPositive q11EdgeS000G027082P01AtanValue
    q11EdgeS000G027082P01AtanMagnitude_exact q11EdgeS000G027082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P01AtanArgument = N3.frac (317369731007253122047) (7548184931250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7548184931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548184931249999999 rfl
  have hInt7 : (0 : Int) * 7548184931250000000 ≤ (317369731007253122047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317369731007253122047 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P01AtanPositive.lo = N3.frac (4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab4ee472558197fb
  have hBridge10 : q11EdgeS000G027082P01AtanPositive.hi = N3.frac (4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f21a6daf53377c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700963444430 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 767489821758466603117388642818464318136543374820501910555476969735614319429148772409361802260925888838393799060807941170146929699541739108773043843585685440112748749737951232 rfl
  have hInt13 : (4562150127660472087320713684724900314130051489605756126263665693561508881772923998202746212036943879118809143448167374368645176246246725854483004409941581681644161833392093057 : Int) * 1099511627776 < ((1700963444430 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2181507776895167607577493955053519758095429444459695158290020223782192617751822534084976223915481166338840014669710926802056896722646411492970626661683152959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G027082P01AtanPositive.lo) = N3.frac (1700963444430) 1099511627776 := root129_rdn_cert (1700963444430 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700963444432 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 767489838359405558843169941988006391358024970580375443001072675619527846986502790701322244246772942907094931683826037354857598029189138431903955786953909945878453218101428223 rfl
  have hInt17 : (4562150127663154185027328719316151068638199078890986054195752624121990926392964795497185979361297093097567878358506941569902278383267968319637355521651197208758524411992655999 : Int) * 1099511627776 ≤ (1700963444432 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2181507760294228651851712655883977684873947848699821625844424517898279090194468515793015781929634112270138882046692830617346228392999012169839714718314928454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G027082P01AtanPositive.hi) = N3.frac (1700963444432) 1099511627776 := root129_rup_cert (1700963444432 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082P01AtanValue.lo = N3.frac (850481722215) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G027082P01AtanValue.hi = N3.frac (106310215277) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700963444430 : Int) * 549755813888 = (850481722215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082P01AtanPositive.lo) = q11EdgeS000G027082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700963444432 : Int) * 68719476736 = (106310215277 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082P01AtanPositive.hi) = q11EdgeS000G027082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082P01 : EV := ⟨⟨((-284348302651 : Rat) / 549755813888), ((-568696605299 : Rat) / 1099511627776)⟩, ⟨((1557893590419 : Rat) / 2199023255552), ((1557893590421 : Rat) / 2199023255552)⟩, ⟨((850481722215 : Rat) / 549755813888), ((106310215277 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G027082P01AtU_exact : edge q11EdgeS000G027082P01U q11EdgeS000G027082Y = q11EdgeS000G027082P01 := by
  refine q11Edge082_exact q11EdgeS000G027082P01U q11EdgeS000G027082Y q11EdgeS000G027082P01LogArgument q11EdgeS000G027082P01AtanArgument q11EdgeS000G027082P01LogValue q11EdgeS000G027082P01AtanValue q11EdgeS000G027082P01
    q11EdgeS000G027082P01LogArgument_exact q11EdgeS000G027082P01AtanArgument_exact q11EdgeS000G027082P01LogValue_exact q11EdgeS000G027082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P01U = N3.frac (317369731007253122047) (156319533497233202500) := rfl
  have hBridge5 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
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
  have hInt17 : 0 < (156319533497233202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156319533497233202499 rfl
  have hInt18 : (0 : Int) * 156319533497233202500 ≤ (317369731007253122047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317369731007253122047 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082P01LogValue.lo = N3.frac (1557893590419) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G027082P01LogValue.hi = N3.frac (1557893590421) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1557893590419 : Int) * (2199023255552 : Int) = (1557893590419 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.lo) = N3.frac (1557893590419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1557893590421 : Int) * (2199023255552 : Int) = (1557893590421 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.hi) = N3.frac (1557893590421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082P01AtanValue.lo = N3.frac (850481722215) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G027082P01AtanValue.hi = N3.frac (106310215277) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1557893590419 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641129665133 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.lo) - (1 : Rat)) = N3.frac (-641129665133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317369731007253122047 : Int) * (-641129665133 : Int) * (343750289457455672946096865280000 : Int) = (-203475149364030480932161889487251 : Int) * 156319533497233202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.lo) - (1 : Rat))) = N3.frac (-203475149364030480932161889487251) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (850481722215 : Int) * (1074219654554548977956552704 : Int) = (80244916499085142158984375 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082P01AtanValue.lo) = N3.frac (80244916499085142158984375) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203475149364030480932161889487251 : Int) * 1074219654554548977956552704 + (80244916499085142158984375 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (-177796776084323235441286889487251 : Int) * 343750289457455672946096865280000 * 1074219654554548977956552704 := rfl
  have hBridge57 : ((q11EdgeS000G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P01AtanValue.lo)) = N3.frac (-177796776084323235441286889487251) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1557893590421 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641129665131 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.hi) - (1 : Rat)) = N3.frac (-641129665131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317369731007253122047 : Int) * (-641129665131 : Int) * (343750289457455672946096865280000 : Int) = (-203475149363395741470147383243157 : Int) * 156319533497233202500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.hi) - (1 : Rat))) = N3.frac (-203475149363395741470147383243157) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134277456819318622244569088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (106310215277 : Int) * (134277456819318622244569088 : Int) = (10030614562397436808828125 : Int) * 62527813398893281 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082P01AtanValue.hi) = N3.frac (10030614562397436808828125) (134277456819318622244569088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134277456819318622244569088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-203475149363395741470147383243157 : Int) * 134277456819318622244569088 + (10030614562397436808828125 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (-177796776083658303239547383243157 : Int) * 343750289457455672946096865280000 * 134277456819318622244569088 := rfl
  have hBridge77 : ((q11EdgeS000G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P01AtanValue.hi)) = N3.frac (-177796776083658303239547383243157) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-568696605302 : Int) * 343750289457455672946096865280000 ≤ (-177796776084323235441286889487251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235692523199006979264458705076224 rfl
  have hInt80 : (-177796776084323235441286889487251 : Int) * 1099511627776 < ((-568696605302 : Int)+1) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108057766258448693681638160203775 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P01AtanValue.lo))) = N3.frac (-568696605302) 1099511627776 := root129_rdn_cert (-568696605302 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-568696605299 : Int)-1) * 343750289457455672946096865280000 < (-177796776083658303239547383243157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279292631779379762542574900871167 rfl
  have hInt84 : (-177796776083658303239547383243157 : Int) * 1099511627776 ≤ (-568696605299 : Int) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64457657678075910403521964408832 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P01AtanValue.hi))) = N3.frac (-568696605299) 1099511627776 := root129_rup_cert (-568696605299 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082P01.g.lo = N3.frac (-284348302651) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-568696605302 : Int) * 549755813888 = (-284348302651 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P01AtanValue.lo))) = q11EdgeS000G027082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082P01.g.hi = N3.frac (-568696605299) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-568696605299 : Int) * 1099511627776 = (-568696605299 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P01AtanValue.hi))) = q11EdgeS000G027082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082P01.l.lo = N3.frac (1557893590419) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1557893590419 : Int) * 2199023255552 = (1557893590419 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.lo) = q11EdgeS000G027082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082P01.l.hi = N3.frac (1557893590421) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1557893590421 : Int) * 2199023255552 = (1557893590421 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P01LogValue.hi) = q11EdgeS000G027082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082P01.a.lo = N3.frac (850481722215) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850481722215 : Int) * 549755813888 = (850481722215 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G027082P01AtanValue.lo = q11EdgeS000G027082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082P01.a.hi = N3.frac (106310215277) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106310215277 : Int) * 68719476736 = (106310215277 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G027082P01AtanValue.hi = q11EdgeS000G027082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082P01_exact : edge (q11EdgeS000G027082X - pinnedEdge 1) q11EdgeS000G027082Y = q11EdgeS000G027082P01 := by
  rw [q11EdgeS000G027082P01U_exact]
  exact q11EdgeS000G027082P01AtU_exact

end Li2Lean.P0.Q11Data
end
