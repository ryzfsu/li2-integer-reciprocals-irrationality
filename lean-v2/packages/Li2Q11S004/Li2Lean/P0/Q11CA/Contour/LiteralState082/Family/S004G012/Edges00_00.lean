/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082P00U : Rat := ((10559094961203824147871 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082P00LogArgument : Rat := ((126098888123246047883693634239317339273832641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082P00AtanArgument : Rat := ((10559094961203824147871 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082P00U_exact : q11EdgeS004G012082X - pinnedEdge 0 = q11EdgeS004G012082P00U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 32 - (8 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (10559094961203824147871 : Int) * 5556984104937970645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G012082X - pinnedEdge 0) = N3.frac (10559094961203824147871) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082P00U = N3.frac (10559094961203824147871) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10559094961203824147871 : Int) * 5556984104937970645000 = (10559094961203824147871 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X - pinnedEdge 0) = q11EdgeS004G012082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082P00LogArgument_exact : q11EdgeS004G012082P00U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082P00LogArgument := by
  have hBridge1 : q11EdgeS004G012082P00U = N3.frac (10559094961203824147871) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10559094961203824147871 : Int) * (10559094961203824147871 : Int) * (30880072342533258745447043090881716025000000 : Int) = (111494486399719988586471134239317339273832641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082P00U * q11EdgeS004G012082P00U) = N3.frac (111494486399719988586471134239317339273832641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00U ^ 2) = (q11EdgeS004G012082P00U * q11EdgeS004G012082P00U) := pow_two q11EdgeS004G012082P00U
  have hBridge8 : (q11EdgeS004G012082P00U ^ 2) = N3.frac (111494486399719988586471134239317339273832641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((111494486399719988586471134239317339273832641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (126098888123246047883693634239317339273832641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082P00U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (126098888123246047883693634239317339273832641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082P00LogArgument = N3.frac (126098888123246047883693634239317339273832641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126098888123246047883693634239317339273832641 : Int) * 30880072342533258745447043090881716025000000 = (126098888123246047883693634239317339273832641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082P00U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082P00AtanArgument_exact : q11EdgeS004G012082P00U / q11EdgeS004G012082Y = q11EdgeS004G012082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G012082P00U = N3.frac (10559094961203824147871) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10559094961203824147871 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (10559094961203824147871 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082P00U / q11EdgeS004G012082Y) = N3.frac (10559094961203824147871) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082P00AtanArgument = N3.frac (10559094961203824147871) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10559094961203824147871 : Int) * 3821570583350000000000 = (10559094961203824147871 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082P00U / q11EdgeS004G012082Y) = q11EdgeS004G012082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082P00LogK : Int := 2
def q11EdgeS004G012082P00LogDown : Rat := ((140308117039 : Rat) / 137438953472)
def q11EdgeS004G012082P00LogUp : Rat := ((1122464936313 : Rat) / 1099511627776)
def q11EdgeS004G012082P00LogY : Rat := ((2869163567 : Rat) / 277747070511)
theorem q11EdgeS004G012082P00LogK_exact : logRed q11EdgeS004G012082P00LogArgument = q11EdgeS004G012082P00LogK := by
  have hBridge1 : q11EdgeS004G012082P00LogArgument = N3.frac (126098888123246047883693634239317339273832641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7582438510395233026416886183502376280447039 : Int) * 126098888123246047883693634239317339273832641 + (30962915333160253497227167957073129547485054 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082P00LogArgument.num = (126098888123246047883693634239317339273832641 : Int) ∧ q11EdgeS004G012082P00LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (-7582438510395233026416886183502376280447039) (30962915333160253497227167957073129547485054) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 126098888123246047883693634239317339273832641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (126098888123246047883693634239317339273832641 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 126098888123246047883693634239317339273832641 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (123520289370133034981788172363526864100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126098888123246047883693634239317339273832641 : Int) * 1 * (123520289370133034981788172363526864100000000 : Int) = (126098888123246047883693634239317339273832641 : Int) * 30880072342533258745447043090881716025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082P00LogArgument / pow2z (2 : Int)) = N3.frac (126098888123246047883693634239317339273832641) (123520289370133034981788172363526864100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (123520289370133034981788172363526864100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123520289370133034981788172363526864099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (126098888123246047883693634239317339273832641 : Int) * 3 ≤ (4 : Int) * 123520289370133034981788172363526864100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115784493110793996276071786736155438578502077 rfl
  have hBridge42 : (q11EdgeS004G012082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (123520289370133034981788172363526864100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123520289370133034981788172363526864099999999 rfl
  have hInt45 : (2 : Int) * 123520289370133034981788172363526864100000000 ≤ (126098888123246047883693634239317339273832641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131256085629472073687504557990898289621497923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G012082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 126098888123246047883693634239317339273832641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G012082P00LogDown_exact : rdn (q11EdgeS004G012082P00LogArgument / pow2z q11EdgeS004G012082P00LogK) = q11EdgeS004G012082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P00LogArgument = N3.frac (126098888123246047883693634239317339273832641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123520289370133034981788172363526864100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126098888123246047883693634239317339273832641 : Int) * 1 * (123520289370133034981788172363526864100000000 : Int) = (126098888123246047883693634239317339273832641 : Int) * 30880072342533258745447043090881716025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P00LogArgument / pow2z q11EdgeS004G012082P00LogK) = N3.frac (126098888123246047883693634239317339273832641) (123520289370133034981788172363526864100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (123520289370133034981788172363526864100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1122464936312 : Int) * 123520289370133034981788172363526864100000000 ≤ (126098888123246047883693634239317339273832641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47788107758698737859915220285401708911036416 rfl
  have hInt18 : (126098888123246047883693634239317339273832641 : Int) * 1099511627776 < ((1122464936312 : Int)+1) * 123520289370133034981788172363526864100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75732181611434297121872952078125155188963583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082P00LogArgument / pow2z q11EdgeS004G012082P00LogK)) = N3.frac (1122464936312) 1099511627776 := root129_rdn_cert (1122464936312 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P00LogDown = N3.frac (140308117039) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122464936312 : Int) * 137438953472 = (140308117039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082P00LogArgument / pow2z q11EdgeS004G012082P00LogK)) = q11EdgeS004G012082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P00LogUp_exact : rup (q11EdgeS004G012082P00LogArgument / pow2z q11EdgeS004G012082P00LogK) = q11EdgeS004G012082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P00LogArgument = N3.frac (126098888123246047883693634239317339273832641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123520289370133034981788172363526864100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126098888123246047883693634239317339273832641 : Int) * 1 * (123520289370133034981788172363526864100000000 : Int) = (126098888123246047883693634239317339273832641 : Int) * 30880072342533258745447043090881716025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P00LogArgument / pow2z q11EdgeS004G012082P00LogK) = N3.frac (126098888123246047883693634239317339273832641) (123520289370133034981788172363526864100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (123520289370133034981788172363526864100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1122464936313 : Int)-1) * 123520289370133034981788172363526864100000000 < (126098888123246047883693634239317339273832641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47788107758698737859915220285401708911036415 rfl
  have hInt18 : (126098888123246047883693634239317339273832641 : Int) * 1099511627776 ≤ (1122464936313 : Int) * 123520289370133034981788172363526864100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75732181611434297121872952078125155188963584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082P00LogArgument / pow2z q11EdgeS004G012082P00LogK)) = N3.frac (1122464936313) 1099511627776 := root129_rup_cert (1122464936313 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P00LogUp = N3.frac (1122464936313) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122464936313 : Int) * 1099511627776 = (1122464936313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082P00LogArgument / pow2z q11EdgeS004G012082P00LogK)) = q11EdgeS004G012082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P00LogY_exact : logCoordinate q11EdgeS004G012082P00LogDown = q11EdgeS004G012082P00LogY := by
  have hBridge1 : q11EdgeS004G012082P00LogDown = N3.frac (140308117039) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((140308117039 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (2869163567 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082P00LogDown - (1 : Rat)) = N3.frac (2869163567) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((140308117039 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (277747070511 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082P00LogDown + (1 : Rat)) = N3.frac (277747070511) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2869163567 : Int) * 137438953472 * (277747070511 : Int) = (2869163567 : Int) * 137438953472 * (277747070511 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082P00LogDown - (1 : Rat)) / (q11EdgeS004G012082P00LogDown + (1 : Rat))) = N3.frac (2869163567) (277747070511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082P00LogDown = ((q11EdgeS004G012082P00LogDown - (1 : Rat)) / (q11EdgeS004G012082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082P00LogDown = N3.frac (2869163567) (277747070511) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt23 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2869163567 : Int) * 277747070511 = (2869163567 : Int) * 277747070511 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082P00LogDown = q11EdgeS004G012082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082P00LogH0 : Rat := ((350630582749908398362864500166486358631197522954583931069605207492640606210115110980207891627516360146582984314001284 : Rat) / 350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795)
def q11EdgeS004G012082P00LogH1 : Rat := ((1515102182468346589322872313784286675487502828291191858715214153618983054158487876293214951001 : Rat) / 4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395)
def q11EdgeS004G012082P00LogH2 : Rat := ((11784183508984866221771710288204415093048065107942023265075001352456224 : Rat) / 58916426410551040302505170099036624176822068915282064973125677468801995)
def q11EdgeS004G012082P00LogH3 : Rat := ((21822546400513713843090409521189662157269823485 : Rat) / 152745146168390632980472296582498954187657987119)
def q11EdgeS004G012082P00LogH4 : Rat := ((31431550957334602417916 : Rat) / 282859262317288821270777)
def q11EdgeS004G012082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P00LogP1 : Rat := ((8232099574200163489 : Rat) / 77143435177442405801121)
def q11EdgeS004G012082P00LogP2 : Rat := ((67767463399546513021094572794328653121 : Rat) / 5951109590976258427810608957759699513804856641)
def q11EdgeS004G012082P00LogP3 : Rat := ((557868506596032013548871116777991115262855173075370099169 : Rat) / 459089036965332781577962364408077590988223913625574532258122162094561)
def q11EdgeS004G012082P00LogP4 : Rat := ((4592429095608876235509505429996642227276744108339464706805927593021943040641 : Rat) / 35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881)
def q11EdgeS004G012082P00LogP5 : Rat := ((37805333602506271959718710569894813600127869520864761329570532691297419190413684959507971356449 : Rat) / 2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601)
def q11EdgeS004G012082P00LogP6 : Rat := ((311217270651687014208615136982100556828673365281444631062202304695861674719782572200784536787869954322744894490561 : Rat) / 210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721)
theorem q11EdgeS004G012082P00LogH6_exact : hsum (q11EdgeS004G012082P00LogY ^ 2) 6 0 = q11EdgeS004G012082P00LogH6 := by
  have hBridge1 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt2 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge6 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge8 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082P00LogH5_exact : hsum (q11EdgeS004G012082P00LogY ^ 2) 5 1 = q11EdgeS004G012082P00LogH5 := by
  have hBridge1 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt2 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge6 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge8 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8232099574200163489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77143435177442405801121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH6)) = q11EdgeS004G012082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 5 0 q11EdgeS004G012082P00LogH6 q11EdgeS004G012082P00LogH5 q11EdgeS004G012082P00LogH6_exact hBridge32
theorem q11EdgeS004G012082P00LogH4_exact : hsum (q11EdgeS004G012082P00LogY ^ 2) 4 2 = q11EdgeS004G012082P00LogH4 := by
  have hBridge1 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt2 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge6 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge8 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P00LogH4 = N3.frac (31431550957334602417916) (282859262317288821270777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (848577786951866463812331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8232099574200163489 : Int) * (1 : Int) * (848577786951866463812331 : Int) = (8232099574200163489 : Int) * 77143435177442405801121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH5) = N3.frac (8232099574200163489) (848577786951866463812331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (848577786951866463812331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (282859262317288821270777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 848577786951866463812331 + (8232099574200163489 : Int) * 9) * (282859262317288821270777 : Int) = (31431550957334602417916 : Int) * 9 * 848577786951866463812331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH5)) = N3.frac (31431550957334602417916) (282859262317288821270777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282859262317288821270777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (282859262317288821270777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31431550957334602417916 : Int) * 282859262317288821270777 = (31431550957334602417916 : Int) * 282859262317288821270777 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH5)) = q11EdgeS004G012082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 4 1 q11EdgeS004G012082P00LogH5 q11EdgeS004G012082P00LogH4 q11EdgeS004G012082P00LogH5_exact hBridge32
theorem q11EdgeS004G012082P00LogH3_exact : hsum (q11EdgeS004G012082P00LogY ^ 2) 3 3 = q11EdgeS004G012082P00LogH3 := by
  have hBridge1 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt2 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge6 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge8 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P00LogH3 = N3.frac (21822546400513713843090409521189662157269823485) (152745146168390632980472296582498954187657987119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P00LogH4 = N3.frac (31431550957334602417916) (282859262317288821270777) := rfl
  have hInt19 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282859262317288821270777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21820735166912947568638899511785564883951141017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8232099574200163489 : Int) * (31431550957334602417916 : Int) * (21820735166912947568638899511785564883951141017 : Int) = (258747657252324921644287057728181902668924 : Int) * 77143435177442405801121 * 282859262317288821270777 := rfl
  have hBridge23 : ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH4) = N3.frac (258747657252324921644287057728181902668924) (21820735166912947568638899511785564883951141017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21820735166912947568638899511785564883951141017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152745146168390632980472296582498954187657987119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21820735166912947568638899511785564883951141017 + (258747657252324921644287057728181902668924 : Int) * 7) * (152745146168390632980472296582498954187657987119 : Int) = (21822546400513713843090409521189662157269823485 : Int) * 7 * 21820735166912947568638899511785564883951141017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH4)) = N3.frac (21822546400513713843090409521189662157269823485) (152745146168390632980472296582498954187657987119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152745146168390632980472296582498954187657987119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152745146168390632980472296582498954187657987119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21822546400513713843090409521189662157269823485 : Int) * 152745146168390632980472296582498954187657987119 = (21822546400513713843090409521189662157269823485 : Int) * 152745146168390632980472296582498954187657987119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH4)) = q11EdgeS004G012082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 3 2 q11EdgeS004G012082P00LogH4 q11EdgeS004G012082P00LogH3 q11EdgeS004G012082P00LogH4_exact hBridge32
theorem q11EdgeS004G012082P00LogH2_exact : hsum (q11EdgeS004G012082P00LogY ^ 2) 2 4 = q11EdgeS004G012082P00LogH2 := by
  have hBridge1 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt2 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge6 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge8 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P00LogH2 = N3.frac (11784183508984866221771710288204415093048065107942023265075001352456224) (58916426410551040302505170099036624176822068915282064973125677468801995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P00LogH3 = N3.frac (21822546400513713843090409521189662157269823485) (152745146168390632980472296582498954187657987119) := rfl
  have hInt19 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152745146168390632980472296582498954187657987119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11783285282110208060501034019807324835364413783056412994625135493760399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8232099574200163489 : Int) * (21822546400513713843090409521189662157269823485 : Int) * (11783285282110208060501034019807324835364413783056412994625135493760399 : Int) = (179645374931632254135253679418051536730264977122054089973171739165 : Int) * 77143435177442405801121 * 152745146168390632980472296582498954187657987119 := rfl
  have hBridge23 : ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH3) = N3.frac (179645374931632254135253679418051536730264977122054089973171739165) (11783285282110208060501034019807324835364413783056412994625135493760399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11783285282110208060501034019807324835364413783056412994625135493760399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58916426410551040302505170099036624176822068915282064973125677468801995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11783285282110208060501034019807324835364413783056412994625135493760399 + (179645374931632254135253679418051536730264977122054089973171739165 : Int) * 5) * (58916426410551040302505170099036624176822068915282064973125677468801995 : Int) = (11784183508984866221771710288204415093048065107942023265075001352456224 : Int) * 5 * 11783285282110208060501034019807324835364413783056412994625135493760399 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH3)) = N3.frac (11784183508984866221771710288204415093048065107942023265075001352456224) (58916426410551040302505170099036624176822068915282064973125677468801995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58916426410551040302505170099036624176822068915282064973125677468801995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58916426410551040302505170099036624176822068915282064973125677468801995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11784183508984866221771710288204415093048065107942023265075001352456224 : Int) * 58916426410551040302505170099036624176822068915282064973125677468801995 = (11784183508984866221771710288204415093048065107942023265075001352456224 : Int) * 58916426410551040302505170099036624176822068915282064973125677468801995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH3)) = q11EdgeS004G012082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 2 3 q11EdgeS004G012082P00LogH3 q11EdgeS004G012082P00LogH2 q11EdgeS004G012082P00LogH3_exact hBridge32
theorem q11EdgeS004G012082P00LogH1_exact : hsum (q11EdgeS004G012082P00LogY ^ 2) 1 5 = q11EdgeS004G012082P00LogH1 := by
  have hBridge1 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt2 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge6 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge8 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P00LogH1 = N3.frac (1515102182468346589322872313784286675487502828291191858715214153618983054158487876293214951001) (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P00LogH2 = N3.frac (11784183508984866221771710288204415093048065107942023265075001352456224) (58916426410551040302505170099036624176822068915282064973125677468801995) := rfl
  have hInt19 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58916426410551040302505170099036624176822068915282064973125677468801995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8232099574200163489 : Int) * (11784183508984866221771710288204415093048065107942023265075001352456224 : Int) * (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 : Int) = (97008572046610905682868559459927056005184338406842554093826844698060889561435932515605536 : Int) * 77143435177442405801121 * 58916426410551040302505170099036624176822068915282064973125677468801995 := rfl
  have hBridge23 : ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH2) = N3.frac (97008572046610905682868559459927056005184338406842554093826844698060889561435932515605536) (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 + (97008572046610905682868559459927056005184338406842554093826844698060889561435932515605536 : Int) * 3) * (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 : Int) = (1515102182468346589322872313784286675487502828291191858715214153618983054158487876293214951001 : Int) * 3 * 4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH2)) = N3.frac (1515102182468346589322872313784286675487502828291191858715214153618983054158487876293214951001) (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1515102182468346589322872313784286675487502828291191858715214153618983054158487876293214951001 : Int) * 4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 = (1515102182468346589322872313784286675487502828291191858715214153618983054158487876293214951001 : Int) * 4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH2)) = q11EdgeS004G012082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 1 4 q11EdgeS004G012082P00LogH2 q11EdgeS004G012082P00LogH1 q11EdgeS004G012082P00LogH2_exact hBridge32
theorem q11EdgeS004G012082P00LogH0_exact : hsum (q11EdgeS004G012082P00LogY ^ 2) 0 6 = q11EdgeS004G012082P00LogH0 := by
  have hBridge1 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt2 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge6 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge8 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P00LogH0 = N3.frac (350630582749908398362864500166486358631197522954583931069605207492640606210115110980207891627516360146582984314001284) (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P00LogH1 = N3.frac (1515102182468346589322872313784286675487502828291191858715214153618983054158487876293214951001) (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395) := rfl
  have hInt19 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8232099574200163489 : Int) * (1515102182468346589322872313784286675487502828291191858715214153618983054158487876293214951001 : Int) * (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 : Int) = (12472472031167414365483549008140136939003113889441504990089915491734433280821864599669778389508813265193324202489 : Int) * 77143435177442405801121 * 4545015521688899935251568335674480245294492931858355048483360980322854979806779321082098036395 := rfl
  have hBridge23 : ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH1) = N3.frac (12472472031167414365483549008140136939003113889441504990089915491734433280821864599669778389508813265193324202489) (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 + (12472472031167414365483549008140136939003113889441504990089915491734433280821864599669778389508813265193324202489 : Int) * 1) * (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 : Int) = (350630582749908398362864500166486358631197522954583931069605207492640606210115110980207891627516360146582984314001284 : Int) * 1 * 350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH1)) = N3.frac (350630582749908398362864500166486358631197522954583931069605207492640606210115110980207891627516360146582984314001284) (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350630582749908398362864500166486358631197522954583931069605207492640606210115110980207891627516360146582984314001284 : Int) * 350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 = (350630582749908398362864500166486358631197522954583931069605207492640606210115110980207891627516360146582984314001284 : Int) * 350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P00LogY ^ 2) * q11EdgeS004G012082P00LogH1)) = q11EdgeS004G012082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 0 5 q11EdgeS004G012082P00LogH1 q11EdgeS004G012082P00LogH0 q11EdgeS004G012082P00LogH1_exact hBridge32
theorem q11EdgeS004G012082P00LogP0_exact : (q11EdgeS004G012082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P00LogP0 := by
  have hBridge1 : q11EdgeS004G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082P00LogP1_exact : (q11EdgeS004G012082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P00LogP1 := by
  have hBridge1 : q11EdgeS004G012082P00LogP1 = N3.frac (8232099574200163489) (77143435177442405801121) := rfl
  have hBridge2 : q11EdgeS004G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt4 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge8 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge10 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8232099574200163489 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 1 * 77143435177442405801121 := rfl
  have hBridge15 : (q11EdgeS004G012082P00LogP0 * (q11EdgeS004G012082P00LogY ^ 2)) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8232099574200163489 : Int) * 77143435177442405801121 = (8232099574200163489 : Int) * 77143435177442405801121 := rfl
  have hBridge19 : (q11EdgeS004G012082P00LogP0 * (q11EdgeS004G012082P00LogY ^ 2)) = q11EdgeS004G012082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 0 q11EdgeS004G012082P00LogP0 q11EdgeS004G012082P00LogP1 q11EdgeS004G012082P00LogP0_exact hBridge19
theorem q11EdgeS004G012082P00LogP2_exact : (q11EdgeS004G012082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P00LogP2 := by
  have hBridge1 : q11EdgeS004G012082P00LogP2 = N3.frac (67767463399546513021094572794328653121) (5951109590976258427810608957759699513804856641) := rfl
  have hBridge2 : q11EdgeS004G012082P00LogP1 = N3.frac (8232099574200163489) (77143435177442405801121) := rfl
  have hBridge3 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt4 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge8 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge10 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge9.trans hBridge8
  have hInt11 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5951109590976258427810608957759699513804856641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8232099574200163489 : Int) * (8232099574200163489 : Int) * (5951109590976258427810608957759699513804856641 : Int) = (67767463399546513021094572794328653121 : Int) * 77143435177442405801121 * 77143435177442405801121 := rfl
  have hBridge15 : (q11EdgeS004G012082P00LogP1 * (q11EdgeS004G012082P00LogY ^ 2)) = N3.frac (67767463399546513021094572794328653121) (5951109590976258427810608957759699513804856641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5951109590976258427810608957759699513804856641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5951109590976258427810608957759699513804856641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67767463399546513021094572794328653121 : Int) * 5951109590976258427810608957759699513804856641 = (67767463399546513021094572794328653121 : Int) * 5951109590976258427810608957759699513804856641 := rfl
  have hBridge19 : (q11EdgeS004G012082P00LogP1 * (q11EdgeS004G012082P00LogY ^ 2)) = q11EdgeS004G012082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 1 q11EdgeS004G012082P00LogP1 q11EdgeS004G012082P00LogP2 q11EdgeS004G012082P00LogP1_exact hBridge19
theorem q11EdgeS004G012082P00LogP3_exact : (q11EdgeS004G012082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P00LogP3 := by
  have hBridge1 : q11EdgeS004G012082P00LogP3 = N3.frac (557868506596032013548871116777991115262855173075370099169) (459089036965332781577962364408077590988223913625574532258122162094561) := rfl
  have hBridge2 : q11EdgeS004G012082P00LogP2 = N3.frac (67767463399546513021094572794328653121) (5951109590976258427810608957759699513804856641) := rfl
  have hBridge3 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt4 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge8 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge10 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge9.trans hBridge8
  have hInt11 : (5951109590976258427810608957759699513804856641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (459089036965332781577962364408077590988223913625574532258122162094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67767463399546513021094572794328653121 : Int) * (8232099574200163489 : Int) * (459089036965332781577962364408077590988223913625574532258122162094561 : Int) = (557868506596032013548871116777991115262855173075370099169 : Int) * 5951109590976258427810608957759699513804856641 * 77143435177442405801121 := rfl
  have hBridge15 : (q11EdgeS004G012082P00LogP2 * (q11EdgeS004G012082P00LogY ^ 2)) = N3.frac (557868506596032013548871116777991115262855173075370099169) (459089036965332781577962364408077590988223913625574532258122162094561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (459089036965332781577962364408077590988223913625574532258122162094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (459089036965332781577962364408077590988223913625574532258122162094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (557868506596032013548871116777991115262855173075370099169 : Int) * 459089036965332781577962364408077590988223913625574532258122162094561 = (557868506596032013548871116777991115262855173075370099169 : Int) * 459089036965332781577962364408077590988223913625574532258122162094561 := rfl
  have hBridge19 : (q11EdgeS004G012082P00LogP2 * (q11EdgeS004G012082P00LogY ^ 2)) = q11EdgeS004G012082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 2 q11EdgeS004G012082P00LogP2 q11EdgeS004G012082P00LogP3 q11EdgeS004G012082P00LogP2_exact hBridge19
theorem q11EdgeS004G012082P00LogP4_exact : (q11EdgeS004G012082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P00LogP4 := by
  have hBridge1 : q11EdgeS004G012082P00LogP4 = N3.frac (4592429095608876235509505429996642227276744108339464706805927593021943040641) (35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881) := rfl
  have hBridge2 : q11EdgeS004G012082P00LogP3 = N3.frac (557868506596032013548871116777991115262855173075370099169) (459089036965332781577962364408077590988223913625574532258122162094561) := rfl
  have hBridge3 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt4 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge8 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge10 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge9.trans hBridge8
  have hInt11 : (459089036965332781577962364408077590988223913625574532258122162094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (557868506596032013548871116777991115262855173075370099169 : Int) * (8232099574200163489 : Int) * (35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881 : Int) = (4592429095608876235509505429996642227276744108339464706805927593021943040641 : Int) * 459089036965332781577962364408077590988223913625574532258122162094561 * 77143435177442405801121 := rfl
  have hBridge15 : (q11EdgeS004G012082P00LogP3 * (q11EdgeS004G012082P00LogY ^ 2)) = N3.frac (4592429095608876235509505429996642227276744108339464706805927593021943040641) (35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4592429095608876235509505429996642227276744108339464706805927593021943040641 : Int) * 35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881 = (4592429095608876235509505429996642227276744108339464706805927593021943040641 : Int) * 35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881 := rfl
  have hBridge19 : (q11EdgeS004G012082P00LogP3 * (q11EdgeS004G012082P00LogY ^ 2)) = q11EdgeS004G012082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 3 q11EdgeS004G012082P00LogP3 q11EdgeS004G012082P00LogP4 q11EdgeS004G012082P00LogP3_exact hBridge19
theorem q11EdgeS004G012082P00LogP5_exact : (q11EdgeS004G012082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P00LogP5 := by
  have hBridge1 : q11EdgeS004G012082P00LogP5 = N3.frac (37805333602506271959718710569894813600127869520864761329570532691297419190413684959507971356449) (2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601) := rfl
  have hBridge2 : q11EdgeS004G012082P00LogP4 = N3.frac (4592429095608876235509505429996642227276744108339464706805927593021943040641) (35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881) := rfl
  have hBridge3 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt4 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge8 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge10 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge9.trans hBridge8
  have hInt11 : (35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4592429095608876235509505429996642227276744108339464706805927593021943040641 : Int) * (8232099574200163489 : Int) * (2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601 : Int) = (37805333602506271959718710569894813600127869520864761329570532691297419190413684959507971356449 : Int) * 35415705363809609885077155862398547365931113754740428949220994651866402440052825878561802881 * 77143435177442405801121 := rfl
  have hBridge15 : (q11EdgeS004G012082P00LogP4 * (q11EdgeS004G012082P00LogY ^ 2)) = N3.frac (37805333602506271959718710569894813600127869520864761329570532691297419190413684959507971356449) (2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37805333602506271959718710569894813600127869520864761329570532691297419190413684959507971356449 : Int) * 2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601 = (37805333602506271959718710569894813600127869520864761329570532691297419190413684959507971356449 : Int) * 2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601 := rfl
  have hBridge19 : (q11EdgeS004G012082P00LogP4 * (q11EdgeS004G012082P00LogY ^ 2)) = q11EdgeS004G012082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 4 q11EdgeS004G012082P00LogP4 q11EdgeS004G012082P00LogP5 q11EdgeS004G012082P00LogP4_exact hBridge19
theorem q11EdgeS004G012082P00LogP6_exact : (q11EdgeS004G012082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P00LogP6 := by
  have hBridge1 : q11EdgeS004G012082P00LogP6 = N3.frac (311217270651687014208615136982100556828673365281444631062202304695861674719782572200784536787869954322744894490561) (210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721) := rfl
  have hBridge2 : q11EdgeS004G012082P00LogP5 = N3.frac (37805333602506271959718710569894813600127869520864761329570532691297419190413684959507971356449) (2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601) := rfl
  have hBridge3 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hInt4 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge8 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge10 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge9.trans hBridge8
  have hInt11 : (2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37805333602506271959718710569894813600127869520864761329570532691297419190413684959507971356449 : Int) * (8232099574200163489 : Int) * (210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721 : Int) = (311217270651687014208615136982100556828673365281444631062202304695861674719782572200784536787869954322744894490561 : Int) * 2732089170996445955442849480136193910344871583174242775828169747354406793066241213887856274149040399999878890829601 * 77143435177442405801121 := rfl
  have hBridge15 : (q11EdgeS004G012082P00LogP5 * (q11EdgeS004G012082P00LogY ^ 2)) = N3.frac (311217270651687014208615136982100556828673365281444631062202304695861674719782572200784536787869954322744894490561) (210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311217270651687014208615136982100556828673365281444631062202304695861674719782572200784536787869954322744894490561 : Int) * 210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721 = (311217270651687014208615136982100556828673365281444631062202304695861674719782572200784536787869954322744894490561 : Int) * 210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721 := rfl
  have hBridge19 : (q11EdgeS004G012082P00LogP5 * (q11EdgeS004G012082P00LogY ^ 2)) = q11EdgeS004G012082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00LogY ^ 2) 5 q11EdgeS004G012082P00LogP5 q11EdgeS004G012082P00LogP6 q11EdgeS004G012082P00LogP5_exact hBridge19
def q11EdgeS004G012082P00LogPositive : QI := ⟨((1546963775507 : Rat) / 1099511627776), ((1546963775509 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082P00LogPositive_exact : logPos q11EdgeS004G012082P00LogArgument q11EdgeS004G012082P00LogK = q11EdgeS004G012082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082P00LogArgument q11EdgeS004G012082P00LogK q11EdgeS004G012082P00LogDown q11EdgeS004G012082P00LogUp q11EdgeS004G012082P00LogY q11EdgeS004G012082P00LogH0 q11EdgeS004G012082P00LogP6 q11EdgeS004G012082P00LogPositive
    q11EdgeS004G012082P00LogDown_exact q11EdgeS004G012082P00LogUp_exact q11EdgeS004G012082P00LogY_exact q11EdgeS004G012082P00LogH0_exact q11EdgeS004G012082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P00LogDown = N3.frac (140308117039) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G012082P00LogUp = N3.frac (1122464936313) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082P00LogY = N3.frac (2869163567) (277747070511) := rfl
  have hBridge7 : q11EdgeS004G012082P00LogH0 = N3.frac (350630582749908398362864500166486358631197522954583931069605207492640606210115110980207891627516360146582984314001284) (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795) := rfl
  have hBridge8 : q11EdgeS004G012082P00LogP6 = N3.frac (311217270651687014208615136982100556828673365281444631062202304695861674719782572200784536787869954322744894490561) (210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (140308117039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140308117038 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (277747070511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277747070510 rfl
  have hInt15 : (0 : Int) * 277747070511 ≤ (2869163567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2869163567 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G012082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2869163567 : Int) * (350630582749908398362864500166486358631197522954583931069605207492640606210115110980207891627516360146582984314001284 : Int) * (97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 : Int) = (1006016493502015849170053269635348094587127922441938410668550602411359847962856223300574140743554275229026678135864972044020028 : Int) * 277747070511 * 350618110277877230948499016617478218494258519840694489564615117577148871776834289115608221849126851333317790989798795 := rfl
  have hBridge21 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0) = N3.frac (1006016493502015849170053269635348094587127922441938410668550602411359847962856223300574140743554275229026678135864972044020028) (97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1006016493502015849170053269635348094587127922441938410668550602411359847962856223300574140743554275229026678135864972044020028 : Int) * (97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 : Int) = (2012032987004031698340106539270696189174255844883876821337101204822719695925712446601148281487108550458053356271729944088040056 : Int) * 1 * 97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) = N3.frac (2012032987004031698340106539270696189174255844883876821337101204822719695925712446601148281487108550458053356271729944088040056) (97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (58538734680463167580314549892761864001492767913723794484150681284318143918857469326586847785346813968036339959054237213857965960316021007005032440431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2869163567 : Int) * (311217270651687014208615136982100556828673365281444631062202304695861674719782572200784536787869954322744894490561 : Int) * (58538734680463167580314549892761864001492767913723794484150681284318143918857469326586847785346813968036339959054237213857965960316021007005032440431 : Int) = (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087 : Int) * 277747070511 * 210762743861756689159517980629816098148782421934085486035309023854959955937511534658199827544559523500163020443279325205274823530705782721 := rfl
  have hBridge31 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) = N3.frac (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087) (58538734680463167580314549892761864001492767913723794484150681284318143918857469326586847785346813968036339959054237213857965960316021007005032440431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (277747070511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2869163567 : Int) * (2869163567 : Int) * (77143435177442405801121 : Int) = (8232099574200163489 : Int) * 277747070511 * 277747070511 := rfl
  have hBridge36 : (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) = N3.frac (8232099574200163489) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G012082P00LogY ^ 2) = (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogY) := pow_two q11EdgeS004G012082P00LogY
  have hBridge38 : (q11EdgeS004G012082P00LogY ^ 2) = N3.frac (8232099574200163489) (77143435177442405801121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77143435177442405801121 - (8232099574200163489 : Int) * 1) * (77143435177442405801121 : Int) = (77135203077868205637632 : Int) * 1 * 77143435177442405801121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2)) = N3.frac (77135203077868205637632) (77143435177442405801121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58538734680463167580314549892761864001492767913723794484150681284318143918857469326586847785346813968036339959054237213857965960316021007005032440431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77143435177442405801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58532487918289188463663630866576134357003909096822326379807773739968826013325768161339213323643400997059113001602082388648198887808348009236531249152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77135203077868205637632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087 : Int) * 77143435177442405801121 * (58532487918289188463663630866576134357003909096822326379807773739968826013325768161339213323643400997059113001602082388648198887808348009236531249152 : Int) = (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087 : Int) * 58538734680463167580314549892761864001492767913723794484150681284318143918857469326586847785346813968036339959054237213857965960316021007005032440431 * (77135203077868205637632 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))) = N3.frac (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087) (58532487918289188463663630866576134357003909096822326379807773739968826013325768161339213323643400997059113001602082388648198887808348009236531249152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58532487918289188463663630866576134357003909096822326379807773739968826013325768161339213323643400997059113001602082388648198887808348009236531249152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29266243959144594231831815433288067178501954548411163189903886869984413006662884080669606661821700498529556500801041194324099443904174004618265624576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087 : Int) * (29266243959144594231831815433288067178501954548411163189903886869984413006662884080669606661821700498529556500801041194324099443904174004618265624576 : Int) = (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087 : Int) * 1 * 58532487918289188463663630866576134357003909096822326379807773739968826013325768161339213323643400997059113001602082388648198887808348009236531249152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2)))) = N3.frac (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087) (29266243959144594231831815433288067178501954548411163189903886869984413006662884080669606661821700498529556500801041194324099443904174004618265624576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G012082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G012082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G012082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1122464936313 : Int) * 137438953472 - (140308117039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G012082P00LogUp - q11EdgeS004G012082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1122464936312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (140308117039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1122464936312 : Int) = (1 : Int) * 1099511627776 * (140308117039 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G012082P00LogUp - q11EdgeS004G012082P00LogDown) / q11EdgeS004G012082P00LogDown) = N3.frac (1) (1122464936312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (29266243959144594231831815433288067178501954548411163189903886869984413006662884080669606661821700498529556500801041194324099443904174004618265624576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2012032987004031698340106539270696189174255844883876821337101204822719695925712446601148281487108550458053356271729944088040056 : Int) * 29266243959144594231831815433288067178501954548411163189903886869984413006662884080669606661821700498529556500801041194324099443904174004618265624576 - (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087 : Int) * 97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245) * (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 : Int) = (232797859577888617877441318166406472777068463820562862885844804355318433845143635792876603693911240060095641444908950476619316815332552839338017912593 : Int) * 97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 * 29266243959144594231831815433288067178501954548411163189903886869984413006662884080669606661821700498529556500801041194324099443904174004618265624576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))))) = N3.frac (232797859577888617877441318166406472777068463820562862885844804355318433845143635792876603693911240060095641444908950476619316815332552839338017912593) (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G012082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((232797859577888617877441318166406472777068463820562862885844804355318433845143635792876603693911240060095641444908950476619316815332552839338017912593 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760) * (1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 : Int) = (1511847974175506191487606111327835942176864670222644923859991823465737965115048328825063255133384377266376123310620373506053034834402753757126501751505507222021996609 : Int) * 11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))))) + ((q11EdgeS004G012082P00LogK : Rat) * L2.lo)) = N3.frac (1511847974175506191487606111327835942176864670222644923859991823465737965115048328825063255133384377266376123310620373506053034834402753757126501751505507222021996609) (1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (29266243959144594231831815433288067178501954548411163189903886869984413006662884080669606661821700498529556500801041194324099443904174004618265624576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2012032987004031698340106539270696189174255844883876821337101204822719695925712446601148281487108550458053356271729944088040056 : Int) * 29266243959144594231831815433288067178501954548411163189903886869984413006662884080669606661821700498529556500801041194324099443904174004618265624576 + (892933254374998728254369888553757248783242680608803636571427363416799332777605090320038001768727680476773810707576646591087 : Int) * 97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245) * (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 : Int) = (232797859577888617877442005725012341526089219685377049278926367452182502623943795791946434629397478816015187874170312396933283931166797673355893049583 : Int) * 97383152997783141067654187778068883467131485358855864880312308752276923171744491155355396624580766381058430857614406396567834245 * 29266243959144594231831815433288067178501954548411163189903886869984413006662884080669606661821700498529556500801041194324099443904174004618265624576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))))) = N3.frac (232797859577888617877442005725012341526089219685377049278926367452182502623943795791946434629397478816015187874170312396933283931166797673355893049583) (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1122464936312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((232797859577888617877442005725012341526089219685377049278926367452182502623943795791946434629397478816015187874170312396933283931166797673355893049583 : Int) * 1122464936312 + (1 : Int) * 11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760) * (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 : Int) = (232797859587926796852806236558269843764751189938014604972082897779512174312518610605341966968127383226247584225784606022498030524407886986823665486063 : Int) * 11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 * 1122464936312 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))))) + ((q11EdgeS004G012082P00LogUp - q11EdgeS004G012082P00LogDown) / q11EdgeS004G012082P00LogDown)) = N3.frac (232797859587926796852806236558269843764751189938014604972082897779512174312518610605341966968127383226247584225784606022498030524407886986823665486063) (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G012082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((232797859587926796852806236558269843764751189938014604972082897779512174312518610605341966968127383226247584225784606022498030524407886986823665486063 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760) * (1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 : Int) = (1511847974176463506836984690109002467878978129237640837729247327923828779335820210663132537788084328810972560756306557905633653903949656973213385691751728190607589311 : Int) * 11267503924270668779255248941815905863723252501138297828112996444943999007565210371057798564801354691933879252808400859814778285903106991778032265461760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))))) + ((q11EdgeS004G012082P00LogUp - q11EdgeS004G012082P00LogDown) / q11EdgeS004G012082P00LogDown)) + ((q11EdgeS004G012082P00LogK : Rat) * L2.hi)) = N3.frac (1511847974176463506836984690109002467878978129237640837729247327923828779335820210663132537788084328810972560756306557905633653903949656973213385691751728190607589311) (1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1546963775507 : Int) * 1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 ≤ (1511847974175506191487606111327835942176864670222644923859991823465737965115048328825063255133384377266376123310620373506053034834402753757126501751505507222021996609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256434381177706277218562420999702450770168712202707972968708107620322159300426991235295356975824254798321158100180610374058694855221722593638472313929325639142211584 rfl
  have hInt114 : (1511847974175506191487606111327835942176864670222644923859991823465737965115048328825063255133384377266376123310620373506053034834402753757126501751505507222021996609 : Int) * 1099511627776 < ((1546963775507 : Int)+1) * 1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818118529080650654396813950557142819741768667742884700153029987181008312459866051048506538623670173067077177624497511175049646924783445537048503686070674360857788415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))))) + ((q11EdgeS004G012082P00LogK : Rat) * L2.lo))) = N3.frac (1546963775507) 1099511627776 := root129_rdn_cert (1546963775507 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1546963775509 : Int)-1) * 1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 < (1511847974176463506836984690109002467878978129237640837729247327923828779335820210663132537788084328810972560756306557905633653903949656973213385691751728190607589311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234460829009540651349046816296167785274250184630929447810425929933092518486421765685279721043884219849899020832886173724252458974835784646666631716057717796908302335 rfl
  have hInt118 : (1511847974176463506836984690109002467878978129237640837729247327923828779335820210663132537788084328810972560756306557905633653903949656973213385691751728190607589311 : Int) * 1099511627776 ≤ (1546963775509 : Int) * 1074552910258356931615376371556845270511937379945592673121738094801330471760293042283801895599494427865398335724678121549108341780005168130686976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 840092081248816280266329555260677485237687195314663225311312164868237953273871276598522174555610208015499314891791947824855882805169383484020344283942282203091697664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))))) + ((q11EdgeS004G012082P00LogUp - q11EdgeS004G012082P00LogDown) / q11EdgeS004G012082P00LogDown)) + ((q11EdgeS004G012082P00LogK : Rat) * L2.hi))) = N3.frac (1546963775509) 1099511627776 := root129_rup_cert (1546963775509 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G012082P00LogPositive.lo = N3.frac (1546963775507) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G012082P00LogPositive.hi = N3.frac (1546963775509) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1546963775507 : Int) * 1099511627776 = (1546963775507 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))))) + ((q11EdgeS004G012082P00LogK : Rat) * L2.lo))) = q11EdgeS004G012082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1546963775509 : Int) * 1099511627776 = (1546963775509 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P00LogY * q11EdgeS004G012082P00LogP6) / ((1 : Rat) - (q11EdgeS004G012082P00LogY ^ 2))))) + ((q11EdgeS004G012082P00LogUp - q11EdgeS004G012082P00LogDown) / q11EdgeS004G012082P00LogDown)) + ((q11EdgeS004G012082P00LogK : Rat) * L2.hi))) = q11EdgeS004G012082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G012082P00LogValue : QI := ⟨((1546963775507 : Rat) / 1099511627776), ((1546963775509 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082P00LogValue_exact : logI q11EdgeS004G012082P00LogArgument = q11EdgeS004G012082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082P00LogArgument q11EdgeS004G012082P00LogK q11EdgeS004G012082P00LogPositive q11EdgeS004G012082P00LogValue q11EdgeS004G012082P00LogK_exact q11EdgeS004G012082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P00LogArgument = N3.frac (126098888123246047883693634239317339273832641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (126098888123246047883693634239317339273832641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126098888123246047883693634239317339273832640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P00LogPositive.lo = N3.frac (1546963775507) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082P00LogPositive.hi = N3.frac (1546963775509) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G012082P00LogValue.lo = N3.frac (1546963775507) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082P00LogValue.hi = N3.frac (1546963775509) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1546963775507 : Int) * 1099511627776 = (1546963775507 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082P00LogPositive.lo = q11EdgeS004G012082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1546963775509 : Int) * 1099511627776 = (1546963775509 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G012082P00LogPositive.hi = q11EdgeS004G012082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082P00AtanMagnitude : Rat := ((10559094961203824147871 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082P00AtanReduced : Rat := ((3821570583350000000000 : Rat) / 10559094961203824147871)
def q11EdgeS004G012082P00AtanRatio : Rat := ((4727187372196175852129 : Rat) / 46057950428165296591484)
def q11EdgeS004G012082P00AtanDown : Rat := ((56424541627 : Rat) / 549755813888)
def q11EdgeS004G012082P00AtanUp : Rat := ((112849083255 : Rat) / 1099511627776)
def q11EdgeS004G012082P00AtanIndex : Nat := 1
theorem q11EdgeS004G012082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082P00AtanArgument = q11EdgeS004G012082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082P00AtanArgument = N3.frac (10559094961203824147871) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (10559094961203824147871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10559094961203824147871 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082P00AtanMagnitude = N3.frac (10559094961203824147871) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10559094961203824147871 : Int) * 3821570583350000000000 = (10559094961203824147871 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082P00AtanArgument = q11EdgeS004G012082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082P00AtanMagnitude = q11EdgeS004G012082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G012082P00AtanMagnitude = N3.frac (10559094961203824147871) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (10559094961203824147871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6737524377853824147870 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (10559094961203824147871 : Int) = (3821570583350000000000 : Int) * 1 * (10559094961203824147871 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082P00AtanMagnitude) = N3.frac (3821570583350000000000) (10559094961203824147871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082P00AtanReduced = N3.frac (3821570583350000000000) (10559094961203824147871) := rfl
  have hInt14 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 10559094961203824147871 = (3821570583350000000000 : Int) * 10559094961203824147871 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082P00AtanMagnitude) = q11EdgeS004G012082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082P00AtanIndex_exact : atIdx q11EdgeS004G012082P00AtanReduced = q11EdgeS004G012082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G012082P00AtanReduced = N3.frac (3821570583350000000000) (10559094961203824147871) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10559094961203824147871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10559094961203824147870 rfl
  have hInt12 : (1 : Int) * 10559094961203824147871 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20013469705596175852129 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10559094961203824147871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10559094961203824147870 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3821570583350000000000 : Int) * 8 < (3 : Int) * 10559094961203824147871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1104720216811472443612 rfl
  have hBridge25 : q11EdgeS004G012082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G012082P00AtanIndex]
theorem q11EdgeS004G012082P00AtanRatio_exact : (q11EdgeS004G012082P00AtanReduced - (q11EdgeS004G012082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082P00AtanReduced * ((q11EdgeS004G012082P00AtanIndex : Rat) / 4)) = q11EdgeS004G012082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G012082P00AtanReduced = N3.frac (3821570583350000000000) (10559094961203824147871) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G012082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G012082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42236379844815296591484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 4 - (1 : Int) * 10559094961203824147871) * (42236379844815296591484 : Int) = (4727187372196175852129 : Int) * 10559094961203824147871 * 4 := rfl
  have hBridge16 : (q11EdgeS004G012082P00AtanReduced - ((q11EdgeS004G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4727187372196175852129) (42236379844815296591484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (1 : Int) * (10559094961203824147871 : Int) = (955392645837500000000 : Int) * 10559094961203824147871 * 4 := rfl
  have hBridge22 : (q11EdgeS004G012082P00AtanReduced * ((q11EdgeS004G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (955392645837500000000) (10559094961203824147871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10559094961203824147871 + (955392645837500000000 : Int) * 1) * (10559094961203824147871 : Int) = (11514487607041324147871 : Int) * 1 * 10559094961203824147871 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082P00AtanReduced * ((q11EdgeS004G012082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11514487607041324147871) (10559094961203824147871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42236379844815296591484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10559094961203824147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46057950428165296591484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11514487607041324147871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4727187372196175852129 : Int) * 10559094961203824147871 * (46057950428165296591484 : Int) = (4727187372196175852129 : Int) * 42236379844815296591484 * (11514487607041324147871 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P00AtanReduced - ((q11EdgeS004G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P00AtanReduced * ((q11EdgeS004G012082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4727187372196175852129) (46057950428165296591484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082P00AtanRatio = N3.frac (4727187372196175852129) (46057950428165296591484) := rfl
  have hInt35 : (46057950428165296591484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46057950428165296591484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4727187372196175852129 : Int) * 46057950428165296591484 = (4727187372196175852129 : Int) * 46057950428165296591484 := rfl
  have hBridge38 : ((q11EdgeS004G012082P00AtanReduced - ((q11EdgeS004G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P00AtanReduced * ((q11EdgeS004G012082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082P00AtanDown_exact : rdn q11EdgeS004G012082P00AtanRatio = q11EdgeS004G012082P00AtanDown := by
  have hBridge1 : q11EdgeS004G012082P00AtanRatio = N3.frac (4727187372196175852129) (46057950428165296591484) := rfl
  have hInt2 : 0 < (46057950428165296591484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112849083254 : Int) * 46057950428165296591484 ≤ (4727187372196175852129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28938773650720321726168 rfl
  have hInt4 : (4727187372196175852129 : Int) * 1099511627776 < ((112849083254 : Int)+1) * 46057950428165296591484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17119176777444974865315 rfl
  have hBridge5 : (rdn q11EdgeS004G012082P00AtanRatio) = N3.frac (112849083254) 1099511627776 := root129_rdn_cert (112849083254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112849083254 : Int) * 549755813888 = (56424541627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082P00AtanRatio) = q11EdgeS004G012082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082P00AtanUp_exact : rup q11EdgeS004G012082P00AtanRatio = q11EdgeS004G012082P00AtanUp := by
  have hBridge1 : q11EdgeS004G012082P00AtanRatio = N3.frac (4727187372196175852129) (46057950428165296591484) := rfl
  have hInt2 : 0 < (46057950428165296591484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112849083255 : Int)-1) * 46057950428165296591484 < (4727187372196175852129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28938773650720321726167 rfl
  have hInt4 : (4727187372196175852129 : Int) * 1099511627776 ≤ (112849083255 : Int) * 46057950428165296591484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17119176777444974865316 rfl
  have hBridge5 : (rup q11EdgeS004G012082P00AtanRatio) = N3.frac (112849083255) 1099511627776 := root129_rup_cert (112849083255 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P00AtanUp = N3.frac (112849083255) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112849083255 : Int) * 1099511627776 = (112849083255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082P00AtanRatio) = q11EdgeS004G012082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082P00AtanH0 : Rat := ((8707299858968953670257977713406113685405626123231001339664346784501065789544362019766691484216008580042563192657738582557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G012082P00AtanH1 : Rat := ((9576517386386461131650597210097611705455986777928074926174087957637780607381354376087758992505307 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G012082P00AtanH2 : Rat := ((18988857178223943521550433918065338560382757127268485105445660667683344237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G012082P00AtanH3 : Rat := ((8969588784861666831650298930452204142760160908495 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G012082P00AtanH4 : Rat := ((3295892443859876728177823 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G012082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P00AtanP1 : Rat := ((3183728897817055807129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G012082P00AtanP2 : Rat := ((10136129694795404976904092005389221647222641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G012082P00AtanP3 : Rat := ((32270689021341704956732459359029141187686828655125550843418007689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G012082P00AtanP4 : Rat := ((102741125189713189646938571409151194268436201922548022846528565856837116002469023014881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G012082P00AtanP5 : Rat := ((327099889260729721988222300794209108441067342991534515857179887605513420711114633198316630272500672432886649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G012082P00AtanP6 : Rat := ((1041397369912144047232411674820956339411722662231678629365600048364835576396562217902597699323318748347914029674643594082063120721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G012082P00AtanH6_exact : hsum (-q11EdgeS004G012082P00AtanDown ^ 2) 6 0 = q11EdgeS004G012082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge8 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (-3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082P00AtanH5_exact : hsum (-q11EdgeS004G012082P00AtanDown ^ 2) 5 1 = q11EdgeS004G012082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge8 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (-3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3183728897817055807129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH6)) = q11EdgeS004G012082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P00AtanDown ^ 2) 5 0 q11EdgeS004G012082P00AtanH6 q11EdgeS004G012082P00AtanH5 q11EdgeS004G012082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38ceac8efeb05350 : q11EdgeS004G012082P00AtanH4 = N3.frac (3295892443859876728177823) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanH4_exact : hsum (-q11EdgeS004G012082P00AtanDown ^ 2) 4 2 = q11EdgeS004G012082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge8 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (-3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P00AtanH4 = N3.frac (3295892443859876728177823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38ceac8efeb05350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3183728897817055807129 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3183728897817055807129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH5) = N3.frac (-3183728897817055807129) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3183728897817055807129 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295892443859876728177823 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH5)) = N3.frac (3295892443859876728177823) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295892443859876728177823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295892443859876728177823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH5)) = q11EdgeS004G012082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P00AtanDown ^ 2) 4 1 q11EdgeS004G012082P00AtanH5 q11EdgeS004G012082P00AtanH4 q11EdgeS004G012082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ccc10df9127cf7e : q11EdgeS004G012082P00AtanH3 = N3.frac (8969588784861666831650298930452204142760160908495) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanH3_exact : hsum (-q11EdgeS004G012082P00AtanDown ^ 2) 3 3 = q11EdgeS004G012082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge8 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (-3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P00AtanH3 = N3.frac (8969588784861666831650298930452204142760160908495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ccc10df9127cf7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P00AtanH4 = N3.frac (3295892443859876728177823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38ceac8efeb05350
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3183728897817055807129 : Int) * (3295892443859876728177823 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10493228017613567819285853139971005908703100167 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH4) = N3.frac (-10493228017613567819285853139971005908703100167) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10493228017613567819285853139971005908703100167 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8969588784861666831650298930452204142760160908495 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH4)) = N3.frac (8969588784861666831650298930452204142760160908495) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8969588784861666831650298930452204142760160908495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8969588784861666831650298930452204142760160908495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH4)) = q11EdgeS004G012082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P00AtanDown ^ 2) 3 2 q11EdgeS004G012082P00AtanH4 q11EdgeS004G012082P00AtanH3 q11EdgeS004G012082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_307ee4c11052ff11 : q11EdgeS004G012082P00AtanH2 = N3.frac (18988857178223943521550433918065338560382757127268485105445660667683344237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanH2_exact : hsum (-q11EdgeS004G012082P00AtanDown ^ 2) 2 4 = q11EdgeS004G012082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge8 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (-3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P00AtanH2 = N3.frac (18988857178223943521550433918065338560382757127268485105445660667683344237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_307ee4c11052ff11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P00AtanH3 = N3.frac (8969588784861666831650298930452204142760160908495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ccc10df9127cf7e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3183728897817055807129 : Int) * (8969588784861666831650298930452204142760160908495 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-28556739015899859443741866433315198762343388717565285092971296137660855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH3) = N3.frac (-28556739015899859443741866433315198762343388717565285092971296137660855) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-28556739015899859443741866433315198762343388717565285092971296137660855 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18988857178223943521550433918065338560382757127268485105445660667683344237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH3)) = N3.frac (18988857178223943521550433918065338560382757127268485105445660667683344237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18988857178223943521550433918065338560382757127268485105445660667683344237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18988857178223943521550433918065338560382757127268485105445660667683344237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH3)) = q11EdgeS004G012082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P00AtanDown ^ 2) 2 3 q11EdgeS004G012082P00AtanH3 q11EdgeS004G012082P00AtanH2 q11EdgeS004G012082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7b33e7e81b56e7bc : q11EdgeS004G012082P00AtanH1 = N3.frac (9576517386386461131650597210097611705455986777928074926174087957637780607381354376087758992505307) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanH1_exact : hsum (-q11EdgeS004G012082P00AtanDown ^ 2) 1 5 = q11EdgeS004G012082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge8 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (-3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P00AtanH1 = N3.frac (9576517386386461131650597210097611705455986777928074926174087957637780607381354376087758992505307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b33e7e81b56e7bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P00AtanH2 = N3.frac (18988857178223943521550433918065338560382757127268485105445660667683344237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_307ee4c11052ff11
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3183728897817055807129 : Int) * (18988857178223943521550433918065338560382757127268485105445660667683344237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-60455373334832404155067128284547249099184016298229563235416171403874796043019980461151985665573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH2) = N3.frac (-60455373334832404155067128284547249099184016298229563235416171403874796043019980461151985665573) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-60455373334832404155067128284547249099184016298229563235416171403874796043019980461151985665573 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9576517386386461131650597210097611705455986777928074926174087957637780607381354376087758992505307 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH2)) = N3.frac (9576517386386461131650597210097611705455986777928074926174087957637780607381354376087758992505307) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9576517386386461131650597210097611705455986777928074926174087957637780607381354376087758992505307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9576517386386461131650597210097611705455986777928074926174087957637780607381354376087758992505307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH2)) = q11EdgeS004G012082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P00AtanDown ^ 2) 1 4 q11EdgeS004G012082P00AtanH2 q11EdgeS004G012082P00AtanH1 q11EdgeS004G012082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d372e7df49d62b99 : q11EdgeS004G012082P00AtanH0 = N3.frac (8707299858968953670257977713406113685405626123231001339664346784501065789544362019766691484216008580042563192657738582557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanH0_exact : hsum (-q11EdgeS004G012082P00AtanDown ^ 2) 0 6 = q11EdgeS004G012082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge8 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (-3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P00AtanH0 = N3.frac (8707299858968953670257977713406113685405626123231001339664346784501065789544362019766691484216008580042563192657738582557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d372e7df49d62b99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P00AtanH1 = N3.frac (9576517386386461131650597210097611705455986777928074926174087957637780607381354376087758992505307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b33e7e81b56e7bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3183728897817055807129 : Int) * (9576517386386461131650597210097611705455986777928074926174087957637780607381354376087758992505307 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-30489035143486039857022219201734112008856857387416113419866760824465470502859405420536200467270312462714630472700933603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH1) = N3.frac (-30489035143486039857022219201734112008856857387416113419866760824465470502859405420536200467270312462714630472700933603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-30489035143486039857022219201734112008856857387416113419866760824465470502859405420536200467270312462714630472700933603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8707299858968953670257977713406113685405626123231001339664346784501065789544362019766691484216008580042563192657738582557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH1)) = N3.frac (8707299858968953670257977713406113685405626123231001339664346784501065789544362019766691484216008580042563192657738582557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8707299858968953670257977713406113685405626123231001339664346784501065789544362019766691484216008580042563192657738582557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8707299858968953670257977713406113685405626123231001339664346784501065789544362019766691484216008580042563192657738582557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P00AtanDown ^ 2)) * q11EdgeS004G012082P00AtanH1)) = q11EdgeS004G012082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P00AtanDown ^ 2) 0 5 q11EdgeS004G012082P00AtanH1 q11EdgeS004G012082P00AtanH0 q11EdgeS004G012082P00AtanH1_exact hBridge33
theorem q11EdgeS004G012082P00AtanP0_exact : (q11EdgeS004G012082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a620c285a7f24ac7 : q11EdgeS004G012082P00AtanP1 = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanP1_exact : (q11EdgeS004G012082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G012082P00AtanP1 = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a620c285a7f24ac7
  have hBridge2 : q11EdgeS004G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge10 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3183728897817055807129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P00AtanP0 * (q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3183728897817055807129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3183728897817055807129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P00AtanP0 * (q11EdgeS004G012082P00AtanDown ^ 2)) = q11EdgeS004G012082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00AtanDown ^ 2) 0 q11EdgeS004G012082P00AtanP0 q11EdgeS004G012082P00AtanP1 q11EdgeS004G012082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3349170d5e6d5560 : q11EdgeS004G012082P00AtanP2 = N3.frac (10136129694795404976904092005389221647222641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanP2_exact : (q11EdgeS004G012082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G012082P00AtanP2 = N3.frac (10136129694795404976904092005389221647222641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3349170d5e6d5560
  have hBridge2 : q11EdgeS004G012082P00AtanP1 = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a620c285a7f24ac7
  have hBridge3 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge10 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3183728897817055807129 : Int) * (3183728897817055807129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10136129694795404976904092005389221647222641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P00AtanP1 * (q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (10136129694795404976904092005389221647222641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10136129694795404976904092005389221647222641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10136129694795404976904092005389221647222641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P00AtanP1 * (q11EdgeS004G012082P00AtanDown ^ 2)) = q11EdgeS004G012082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00AtanDown ^ 2) 1 q11EdgeS004G012082P00AtanP1 q11EdgeS004G012082P00AtanP2 q11EdgeS004G012082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e5d25b2f4d390d9c : q11EdgeS004G012082P00AtanP3 = N3.frac (32270689021341704956732459359029141187686828655125550843418007689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanP3_exact : (q11EdgeS004G012082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G012082P00AtanP3 = N3.frac (32270689021341704956732459359029141187686828655125550843418007689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5d25b2f4d390d9c
  have hBridge2 : q11EdgeS004G012082P00AtanP2 = N3.frac (10136129694795404976904092005389221647222641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3349170d5e6d5560
  have hBridge3 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge10 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10136129694795404976904092005389221647222641 : Int) * (3183728897817055807129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (32270689021341704956732459359029141187686828655125550843418007689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P00AtanP2 * (q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (32270689021341704956732459359029141187686828655125550843418007689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32270689021341704956732459359029141187686828655125550843418007689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (32270689021341704956732459359029141187686828655125550843418007689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P00AtanP2 * (q11EdgeS004G012082P00AtanDown ^ 2)) = q11EdgeS004G012082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00AtanDown ^ 2) 2 q11EdgeS004G012082P00AtanP2 q11EdgeS004G012082P00AtanP3 q11EdgeS004G012082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a0677d637aaf1bd5 : q11EdgeS004G012082P00AtanP4 = N3.frac (102741125189713189646938571409151194268436201922548022846528565856837116002469023014881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanP4_exact : (q11EdgeS004G012082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G012082P00AtanP4 = N3.frac (102741125189713189646938571409151194268436201922548022846528565856837116002469023014881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a0677d637aaf1bd5
  have hBridge2 : q11EdgeS004G012082P00AtanP3 = N3.frac (32270689021341704956732459359029141187686828655125550843418007689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5d25b2f4d390d9c
  have hBridge3 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge10 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32270689021341704956732459359029141187686828655125550843418007689 : Int) * (3183728897817055807129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (102741125189713189646938571409151194268436201922548022846528565856837116002469023014881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P00AtanP3 * (q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (102741125189713189646938571409151194268436201922548022846528565856837116002469023014881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102741125189713189646938571409151194268436201922548022846528565856837116002469023014881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (102741125189713189646938571409151194268436201922548022846528565856837116002469023014881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P00AtanP3 * (q11EdgeS004G012082P00AtanDown ^ 2)) = q11EdgeS004G012082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00AtanDown ^ 2) 3 q11EdgeS004G012082P00AtanP3 q11EdgeS004G012082P00AtanP4 q11EdgeS004G012082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f792efe4b04b72e7 : q11EdgeS004G012082P00AtanP5 = N3.frac (327099889260729721988222300794209108441067342991534515857179887605513420711114633198316630272500672432886649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanP5_exact : (q11EdgeS004G012082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G012082P00AtanP5 = N3.frac (327099889260729721988222300794209108441067342991534515857179887605513420711114633198316630272500672432886649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f792efe4b04b72e7
  have hBridge2 : q11EdgeS004G012082P00AtanP4 = N3.frac (102741125189713189646938571409151194268436201922548022846528565856837116002469023014881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a0677d637aaf1bd5
  have hBridge3 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge10 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102741125189713189646938571409151194268436201922548022846528565856837116002469023014881 : Int) * (3183728897817055807129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (327099889260729721988222300794209108441067342991534515857179887605513420711114633198316630272500672432886649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P00AtanP4 * (q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (327099889260729721988222300794209108441067342991534515857179887605513420711114633198316630272500672432886649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (327099889260729721988222300794209108441067342991534515857179887605513420711114633198316630272500672432886649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (327099889260729721988222300794209108441067342991534515857179887605513420711114633198316630272500672432886649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P00AtanP4 * (q11EdgeS004G012082P00AtanDown ^ 2)) = q11EdgeS004G012082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00AtanDown ^ 2) 4 q11EdgeS004G012082P00AtanP4 q11EdgeS004G012082P00AtanP5 q11EdgeS004G012082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_79201c83228a1c6d : q11EdgeS004G012082P00AtanP6 = N3.frac (1041397369912144047232411674820956339411722662231678629365600048364835576396562217902597699323318748347914029674643594082063120721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanP6_exact : (q11EdgeS004G012082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G012082P00AtanP6 = N3.frac (1041397369912144047232411674820956339411722662231678629365600048364835576396562217902597699323318748347914029674643594082063120721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79201c83228a1c6d
  have hBridge2 : q11EdgeS004G012082P00AtanP5 = N3.frac (327099889260729721988222300794209108441067342991534515857179887605513420711114633198316630272500672432886649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f792efe4b04b72e7
  have hBridge3 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56424541627 : Int) * (56424541627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3183728897817055807129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P00AtanDown ^ 2) = (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanDown) := pow_two q11EdgeS004G012082P00AtanDown
  have hBridge10 : (q11EdgeS004G012082P00AtanDown ^ 2) = N3.frac (3183728897817055807129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (327099889260729721988222300794209108441067342991534515857179887605513420711114633198316630272500672432886649 : Int) * (3183728897817055807129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1041397369912144047232411674820956339411722662231678629365600048364835576396562217902597699323318748347914029674643594082063120721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P00AtanP5 * (q11EdgeS004G012082P00AtanDown ^ 2)) = N3.frac (1041397369912144047232411674820956339411722662231678629365600048364835576396562217902597699323318748347914029674643594082063120721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1041397369912144047232411674820956339411722662231678629365600048364835576396562217902597699323318748347914029674643594082063120721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1041397369912144047232411674820956339411722662231678629365600048364835576396562217902597699323318748347914029674643594082063120721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P00AtanP5 * (q11EdgeS004G012082P00AtanDown ^ 2)) = q11EdgeS004G012082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P00AtanDown ^ 2) 5 q11EdgeS004G012082P00AtanP5 q11EdgeS004G012082P00AtanP6 q11EdgeS004G012082P00AtanP5_exact hBridge19
def q11EdgeS004G012082P00AtanSeries : QI := ⟨((1930343309138856383303670823560228514006744043077076444938576360843602566854613142512407350380042438417898548781581027075346044616359834261392748878920845053 : Rat) / (45045 * 2 ^ 507)), ((1930343309156429017888271435083869929492078451273862803464399683152582081090682067373159461581048970861980329815709475904480314163716796312312932837695781123 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G012082P00AtanShifted : QI := ⟨((625035175375638613846889426320568924935317262461559140261729630998910623315545057086039830390284910718877253595122492298722479345506915294209736072360742256672304841970797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((625035175377314470877981858417661356326292156551214802293055216783418950486612417862729363623634039934805265276601608656087406862740535323751170640477783310225153560849299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G012082P00AtanPositive : QI := ⟨((2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G012082P00AtanValue : QI := ⟨((672648311015 : Rat) / 549755813888), ((84081038877 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_a2614a2ea493342b : q11EdgeS004G012082P00AtanSeries.lo = N3.frac (1930343309138856383303670823560228514006744043077076444938576360843602566854613142512407350380042438417898548781581027075346044616359834261392748878920845053) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b762952ac66cf3e : q11EdgeS004G012082P00AtanSeries.hi = N3.frac (1930343309156429017888271435083869929492078451273862803464399683152582081090682067373159461581048970861980329815709475904480314163716796312312932837695781123) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanSeries_exact : atser q11EdgeS004G012082P00AtanRatio = q11EdgeS004G012082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082P00AtanRatio q11EdgeS004G012082P00AtanDown q11EdgeS004G012082P00AtanUp q11EdgeS004G012082P00AtanH0 q11EdgeS004G012082P00AtanP6 q11EdgeS004G012082P00AtanSeries
    q11EdgeS004G012082P00AtanDown_exact q11EdgeS004G012082P00AtanUp_exact q11EdgeS004G012082P00AtanH0_exact q11EdgeS004G012082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P00AtanDown = N3.frac (56424541627) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G012082P00AtanUp = N3.frac (112849083255) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082P00AtanH0 = N3.frac (8707299858968953670257977713406113685405626123231001339664346784501065789544362019766691484216008580042563192657738582557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d372e7df49d62b99
  have hBridge7 : q11EdgeS004G012082P00AtanP6 = N3.frac (1041397369912144047232411674820956339411722662231678629365600048364835576396562217902597699323318748347914029674643594082063120721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79201c83228a1c6d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (56424541627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56424541627 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G012082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (56424541627 : Int) * (8707299858968953670257977713406113685405626123231001339664346784501065789544362019766691484216008580042563192657738582557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (491305403351164955668105695318921537598464133570246266826783701349843985068011476147483480479212589584400768295894591415171422600239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanH0) = N3.frac (491305403351164955668105695318921537598464133570246266826783701349843985068011476147483480479212589584400768295894591415171422600239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56424541627 : Int) * (1041397369912144047232411674820956339411722662231678629365600048364835576396562217902597699323318748347914029674643594082063120721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (58760369248856089125885466689535838745086286046870611540725604530794878263398363523740568516903028447946412645994240740672261409163590753067 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanP6) = N3.frac (58760369248856089125885466689535838745086286046870611540725604530794878263398363523740568516903028447946412645994240740672261409163590753067) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (58760369248856089125885466689535838745086286046870611540725604530794878263398363523740568516903028447946412645994240740672261409163590753067 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (58760369248856089125885466689535838745086286046870611540725604530794878263398363523740568516903028447946412645994240740672261409163590753067 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanP6) / (13 : Rat)) = N3.frac (58760369248856089125885466689535838745086286046870611540725604530794878263398363523740568516903028447946412645994240740672261409163590753067) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((491305403351164955668105695318921537598464133570246266826783701349843985068011476147483480479212589584400768295894591415171422600239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (58760369248856089125885466689535838745086286046870611540725604530794878263398363523740568516903028447946412645994240740672261409163590753067 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1930343309138856383303670823560228514006744043077076444938576360843602566854613142512407350380042438417898548781581027075346044616359834261392748878920845053 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanH0) - ((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanP6) / (13 : Rat))) = N3.frac (1930343309138856383303670823560228514006744043077076444938576360843602566854613142512407350380042438417898548781581027075346044616359834261392748878920845053) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((491305403351164955668105695318921537598464133570246266826783701349843985068011476147483480479212589584400768295894591415171422600239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (58760369248856089125885466689535838745086286046870611540725604530794878263398363523740568516903028447946412645994240740672261409163590753067 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1930343309139263592662565396257870900290902526439579892900881174181579795294011551018772701039261960557720686768725295714982784704692693032958252562839599363 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanH0) + ((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanP6) / (13 : Rat))) = N3.frac (1930343309139263592662565396257870900290902526439579892900881174181579795294011551018772701039261960557720686768725295714982784704692693032958252562839599363) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((112849083255 : Int) * 549755813888 - (56424541627 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G012082P00AtanUp - q11EdgeS004G012082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1930343309139263592662565396257870900290902526439579892900881174181579795294011551018772701039261960557720686768725295714982784704692693032958252562839599363 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1930343309156429017888271435083869929492078451273862803464399683152582081090682067373159461581048970861980329815709475904480314163716796312312932837695781123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanH0) + ((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P00AtanUp - q11EdgeS004G012082P00AtanDown)) = N3.frac (1930343309156429017888271435083869929492078451273862803464399683152582081090682067373159461581048970861980329815709475904480314163716796312312932837695781123) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G012082P00AtanSeries.lo = N3.frac (1930343309138856383303670823560228514006744043077076444938576360843602566854613142512407350380042438417898548781581027075346044616359834261392748878920845053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2614a2ea493342b
  have hBridge52 : q11EdgeS004G012082P00AtanSeries.hi = N3.frac (1930343309156429017888271435083869929492078451273862803464399683152582081090682067373159461581048970861980329815709475904480314163716796312312932837695781123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b762952ac66cf3e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1930343309138856383303670823560228514006744043077076444938576360843602566854613142512407350380042438417898548781581027075346044616359834261392748878920845053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1930343309138856383303670823560228514006744043077076444938576360843602566854613142512407350380042438417898548781581027075346044616359834261392748878920845053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanH0) - ((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanP6) / (13 : Rat))) = q11EdgeS004G012082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1930343309156429017888271435083869929492078451273862803464399683152582081090682067373159461581048970861980329815709475904480314163716796312312932837695781123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1930343309156429017888271435083869929492078451273862803464399683152582081090682067373159461581048970861980329815709475904480314163716796312312932837695781123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanH0) + ((q11EdgeS004G012082P00AtanDown * q11EdgeS004G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P00AtanUp - q11EdgeS004G012082P00AtanDown)) = q11EdgeS004G012082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6ee4e37b166e717e : q11EdgeS004G012082P00AtanShifted.lo = N3.frac (625035175375638613846889426320568924935317262461559140261729630998910623315545057086039830390284910718877253595122492298722479345506915294209736072360742256672304841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21f0af47706c3cee : q11EdgeS004G012082P00AtanShifted.hi = N3.frac (625035175377314470877981858417661356326292156551214802293055216783418950486612417862729363623634039934805265276601608656087406862740535323751170640477783310225153560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanShifted_exact : atanS q11EdgeS004G012082P00AtanReduced = q11EdgeS004G012082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082P00AtanReduced q11EdgeS004G012082P00AtanRatio q11EdgeS004G012082P00AtanIndex q11EdgeS004G012082P00AtanSeries q11EdgeS004G012082P00AtanShifted
    q11EdgeS004G012082P00AtanIndex_exact q11EdgeS004G012082P00AtanRatio_exact q11EdgeS004G012082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082P00AtanSeries.lo = N3.frac (1930343309138856383303670823560228514006744043077076444938576360843602566854613142512407350380042438417898548781581027075346044616359834261392748878920845053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2614a2ea493342b
  have hBridge9 : q11EdgeS004G012082P00AtanSeries.hi = N3.frac (1930343309156429017888271435083869929492078451273862803464399683152582081090682067373159461581048970861980329815709475904480314163716796312312932837695781123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b762952ac66cf3e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1930343309138856383303670823560228514006744043077076444938576360843602566854613142512407350380042438417898548781581027075346044616359834261392748878920845053 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (625035175375638613846889426320568924935317262461559140261729630998910623315545057086039830390284910718877253595122492298722479345506915294209736072360742256672304841970797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G012082P00AtanSeries.lo) = N3.frac (625035175375638613846889426320568924935317262461559140261729630998910623315545057086039830390284910718877253595122492298722479345506915294209736072360742256672304841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1930343309156429017888271435083869929492078451273862803464399683152582081090682067373159461581048970861980329815709475904480314163716796312312932837695781123 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (625035175377314470877981858417661356326292156551214802293055216783418950486612417862729363623634039934805265276601608656087406862740535323751170640477783310225153560849299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G012082P00AtanSeries.hi) = N3.frac (625035175377314470877981858417661356326292156551214802293055216783418950486612417862729363623634039934805265276601608656087406862740535323751170640477783310225153560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082P00AtanShifted.lo = N3.frac (625035175375638613846889426320568924935317262461559140261729630998910623315545057086039830390284910718877253595122492298722479345506915294209736072360742256672304841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ee4e37b166e717e
  have hBridge21 : q11EdgeS004G012082P00AtanShifted.hi = N3.frac (625035175377314470877981858417661356326292156551214802293055216783418950486612417862729363623634039934805265276601608656087406862740535323751170640477783310225153560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21f0af47706c3cee
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (625035175375638613846889426320568924935317262461559140261729630998910623315545057086039830390284910718877253595122492298722479345506915294209736072360742256672304841970797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (625035175375638613846889426320568924935317262461559140261729630998910623315545057086039830390284910718877253595122492298722479345506915294209736072360742256672304841970797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G012082P00AtanSeries.lo) = q11EdgeS004G012082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (625035175377314470877981858417661356326292156551214802293055216783418950486612417862729363623634039934805265276601608656087406862740535323751170640477783310225153560849299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (625035175377314470877981858417661356326292156551214802293055216783418950486612417862729363623634039934805265276601608656087406862740535323751170640477783310225153560849299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G012082P00AtanSeries.hi) = q11EdgeS004G012082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_46b3eb8cb429e7d2 : q11EdgeS004G012082P00AtanPositive.lo = N3.frac (2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21e488f5a544f4f5 : q11EdgeS004G012082P00AtanPositive.hi = N3.frac (2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P00AtanPositive_exact : atanP q11EdgeS004G012082P00AtanMagnitude = q11EdgeS004G012082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082P00AtanMagnitude q11EdgeS004G012082P00AtanReduced q11EdgeS004G012082P00AtanShifted q11EdgeS004G012082P00AtanPositive
    q11EdgeS004G012082P00AtanReduced_exact q11EdgeS004G012082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P00AtanMagnitude = N3.frac (10559094961203824147871) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (10559094961203824147871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6737524377853824147870 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082P00AtanShifted.lo = N3.frac (625035175375638613846889426320568924935317262461559140261729630998910623315545057086039830390284910718877253595122492298722479345506915294209736072360742256672304841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ee4e37b166e717e
  have hBridge24 : q11EdgeS004G012082P00AtanShifted.hi = N3.frac (625035175377314470877981858417661356326292156551214802293055216783418950486612417862729363623634039934805265276601608656087406862740535323751170640477783310225153560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21f0af47706c3cee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (625035175377314470877981858417661356326292156551214802293055216783418950486612417862729363623634039934805265276601608656087406862740535323751170640477783310225153560849299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P00AtanShifted.hi) = N3.frac (2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (625035175375638613846889426320568924935317262461559140261729630998910623315545057086039830390284910718877253595122492298722479345506915294209736072360742256672304841970797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P00AtanShifted.lo) = N3.frac (2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082P00AtanPositive.lo = N3.frac (2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46b3eb8cb429e7d2
  have hBridge46 : q11EdgeS004G012082P00AtanPositive.hi = N3.frac (2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21e488f5a544f4f5
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P00AtanShifted.hi) = q11EdgeS004G012082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P00AtanShifted.lo) = q11EdgeS004G012082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082P00AtanValue_exact : atanI q11EdgeS004G012082P00AtanArgument = q11EdgeS004G012082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082P00AtanArgument q11EdgeS004G012082P00AtanMagnitude q11EdgeS004G012082P00AtanPositive q11EdgeS004G012082P00AtanValue
    q11EdgeS004G012082P00AtanMagnitude_exact q11EdgeS004G012082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P00AtanArgument = N3.frac (10559094961203824147871) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (10559094961203824147871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10559094961203824147871 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P00AtanPositive.lo = N3.frac (2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46b3eb8cb429e7d2
  have hBridge10 : q11EdgeS004G012082P00AtanPositive.hi = N3.frac (2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21e488f5a544f4f5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1345296622030 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1480875554727197938269007153537287705995090196672901549397512358412970580001679117375098391601452529284778568754016166893067898456373962822714348602307751962030907857043456 rfl
  have hInt13 : (2202280862032414158269109038538564041248101497493209826355355711765484510717574795590469604601449865275970714459464442907661276665058792728873801524880486238540095429891181 : Int) * 1099511627776 < ((1345296622030 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 319049737419795598532068650827936949908213526032296856880256924739987755680066064811387220078483417478669803884239978109497913568887359566045215915068248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G012082P00AtanPositive.lo) = N3.frac (1345296622030) 1099511627776 := root129_rdn_cert (1345296622030 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1345296622032 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1523574564651692999275445932155979813986168556466271491119785996264610711850507623446679632010225661294623307278653197508430105594321687644829703218639142237953751030693887 rfl
  have hInt17 : (2202280862034090015309201097096391440323081770604691611666197816163518829920031002782923929513207720402831154199343238998843446045483693483428065153123833904036741971356563 : Int) * 1099511627776 ≤ (1345296622032 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 276350727495300537525629872209244841917135166238926915157983286888347623831237558739805979669710285468825065359602947494135706430939634743929861298736857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G012082P00AtanPositive.hi) = N3.frac (1345296622032) 1099511627776 := root129_rup_cert (1345296622032 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082P00AtanValue.lo = N3.frac (672648311015) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G012082P00AtanValue.hi = N3.frac (84081038877) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1345296622030 : Int) * 549755813888 = (672648311015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082P00AtanPositive.lo) = q11EdgeS004G012082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1345296622032 : Int) * 68719476736 = (84081038877 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082P00AtanPositive.hi) = q11EdgeS004G012082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082P00 : EV := ⟨⟨((76415866029 : Rat) / 274877906944), ((38207933015 : Rat) / 137438953472)⟩, ⟨((1546963775507 : Rat) / 2199023255552), ((1546963775509 : Rat) / 2199023255552)⟩, ⟨((672648311015 : Rat) / 549755813888), ((84081038877 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G012082P00AtU_exact : edge q11EdgeS004G012082P00U q11EdgeS004G012082Y = q11EdgeS004G012082P00 := by
  refine q11Edge082_exact q11EdgeS004G012082P00U q11EdgeS004G012082Y q11EdgeS004G012082P00LogArgument q11EdgeS004G012082P00AtanArgument q11EdgeS004G012082P00LogValue q11EdgeS004G012082P00AtanValue q11EdgeS004G012082P00
    q11EdgeS004G012082P00LogArgument_exact q11EdgeS004G012082P00AtanArgument_exact q11EdgeS004G012082P00LogValue_exact q11EdgeS004G012082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P00U = N3.frac (10559094961203824147871) (5556984104937970645000) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (5556984104937970645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5556984104937970644999 rfl
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (10559094961203824147871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10559094961203824147871 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082P00LogValue.lo = N3.frac (1546963775507) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082P00LogValue.hi = N3.frac (1546963775509) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1546963775507 : Int) * (2199023255552 : Int) = (1546963775507 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.lo) = N3.frac (1546963775507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1546963775509 : Int) * (2199023255552 : Int) = (1546963775509 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.hi) = N3.frac (1546963775509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082P00AtanValue.lo = N3.frac (672648311015) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G012082P00AtanValue.hi = N3.frac (84081038877) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1546963775507 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652059480045 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.lo) - (1 : Rat)) = N3.frac (-652059480045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10559094961203824147871 : Int) * (-652059480045 : Int) * (2443987455498282601357621854208000 : Int) = (-1377031594029669004225275890746839 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1377031594029669004225275890746839) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (672648311015 : Int) * (4773412999020083205776605184 : Int) = (4016520309867165282187890625 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082P00AtanValue.lo) = N3.frac (4016520309867165282187890625) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1377031594029669004225275890746839 : Int) * 4773412999020083205776605184 + (4016520309867165282187890625 : Int) * 2443987455498282601357621854208000) * (2443987455498282601357621854208000 : Int) = (679426804622319620254924109253161 : Int) * 2443987455498282601357621854208000 * 4773412999020083205776605184 := rfl
  have hBridge57 : ((q11EdgeS004G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P00AtanValue.lo)) = N3.frac (679426804622319620254924109253161) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1546963775509 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652059480043 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.hi) - (1 : Rat)) = N3.frac (-652059480043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10559094961203824147871 : Int) * (-652059480043 : Int) * (12219937277491413006788109271040000 : Int) = (-6885157970127226831203971805438453 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.hi) - (1 : Rat))) = N3.frac (-6885157970127226831203971805438453) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (596676624877510400722075648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (84081038877 : Int) * (596676624877510400722075648 : Int) = (502065038734142060778046875 : Int) * 1111396820987594129 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082P00AtanValue.hi) = N3.frac (502065038734142060778046875) (596676624877510400722075648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (596676624877510400722075648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6885157970127226831203971805438453 : Int) * 596676624877510400722075648 + (502065038734142060778046875 : Int) * 12219937277491413006788109271040000) * (12219937277491413006788109271040000 : Int) = (3397134023148002573530428194561547 : Int) * 12219937277491413006788109271040000 * 596676624877510400722075648 := rfl
  have hBridge77 : ((q11EdgeS004G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P00AtanValue.hi)) = N3.frac (3397134023148002573530428194561547) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2443987455498282601357621854208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (305663464116 : Int) * 2443987455498282601357621854208000 ≤ (679426804622319620254924109253161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1279515747731206927485523183271936 rfl
  have hInt80 : (679426804622319620254924109253161 : Int) * 1099511627776 < ((305663464116 : Int)+1) * 2443987455498282601357621854208000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1164471707767075673872098670936063 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P00AtanValue.lo))) = N3.frac (305663464116) 1099511627776 := root129_rdn_cert (305663464116 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12219937277491413006788109271040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((305663464120 : Int)-1) * 12219937277491413006788109271040000 < (3397134023148002573530428194561547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9764907454491093664265086772969471 rfl
  have hInt84 : (3397134023148002573530428194561547 : Int) * 1099511627776 ≤ (305663464120 : Int) * 12219937277491413006788109271040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2455029823000319342523022498070528 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P00AtanValue.hi))) = N3.frac (305663464120) 1099511627776 := root129_rup_cert (305663464120 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082P00.g.lo = N3.frac (76415866029) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (305663464116 : Int) * 274877906944 = (76415866029 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P00AtanValue.lo))) = q11EdgeS004G012082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082P00.g.hi = N3.frac (38207933015) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (305663464120 : Int) * 137438953472 = (38207933015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P00AtanValue.hi))) = q11EdgeS004G012082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082P00.l.lo = N3.frac (1546963775507) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1546963775507 : Int) * 2199023255552 = (1546963775507 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.lo) = q11EdgeS004G012082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082P00.l.hi = N3.frac (1546963775509) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1546963775509 : Int) * 2199023255552 = (1546963775509 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P00LogValue.hi) = q11EdgeS004G012082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082P00.a.lo = N3.frac (672648311015) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (672648311015 : Int) * 549755813888 = (672648311015 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G012082P00AtanValue.lo = q11EdgeS004G012082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082P00.a.hi = N3.frac (84081038877) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (84081038877 : Int) * 68719476736 = (84081038877 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G012082P00AtanValue.hi = q11EdgeS004G012082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082P00_exact : edge (q11EdgeS004G012082X - pinnedEdge 0) q11EdgeS004G012082Y = q11EdgeS004G012082P00 := by
  rw [q11EdgeS004G012082P00U_exact]
  exact q11EdgeS004G012082P00AtU_exact

end Li2Lean.P0.Q11Data
end
