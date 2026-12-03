/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G026.Coordinates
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
def q11EdgeS004G026082P00U : Rat := ((10375659998139245033031 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082P00LogArgument : Rat := ((134277104052134118650621759967099804281046961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082P00AtanArgument : Rat := ((10375659998139245033031 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082P00U_exact : q11EdgeS004G026082X - pinnedEdge 0 = q11EdgeS004G026082P00U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 32 - (8 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (10375659998139245033031 : Int) * 6015342333485144845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G026082X - pinnedEdge 0) = N3.frac (10375659998139245033031) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082P00U = N3.frac (10375659998139245033031) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10375659998139245033031 : Int) * 6015342333485144845000 = (10375659998139245033031 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X - pinnedEdge 0) = q11EdgeS004G026082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082P00LogArgument_exact : q11EdgeS004G026082P00U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082P00LogArgument := by
  have hBridge1 : q11EdgeS004G026082P00U = N3.frac (10375659998139245033031) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10375659998139245033031 : Int) * (10375659998139245033031 : Int) * (36184343389018507536765812290630074025000000 : Int) = (107654320396986878242299259967099804281046961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082P00U * q11EdgeS004G026082P00U) = N3.frac (107654320396986878242299259967099804281046961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00U ^ 2) = (q11EdgeS004G026082P00U * q11EdgeS004G026082P00U) := pow_two q11EdgeS004G026082P00U
  have hBridge8 : (q11EdgeS004G026082P00U ^ 2) = N3.frac (107654320396986878242299259967099804281046961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt10 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031945418230000000 : Int) * (1031945418230000000 : Int) * (1447373735560740301470632491625202961 : Int) = (1064911346205889616332900000000000000 : Int) * 1203068466697028969 * 1203068466697028969 := rfl
  have hBridge14 : (q11EdgeS004G026082Y * q11EdgeS004G026082Y) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G026082Y ^ 2) = (q11EdgeS004G026082Y * q11EdgeS004G026082Y) := pow_two q11EdgeS004G026082Y
  have hBridge16 : (q11EdgeS004G026082Y ^ 2) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := hBridge15.trans hBridge14
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((107654320396986878242299259967099804281046961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (134277104052134118650621759967099804281046961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082P00U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (134277104052134118650621759967099804281046961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082P00LogArgument = N3.frac (134277104052134118650621759967099804281046961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134277104052134118650621759967099804281046961 : Int) * 36184343389018507536765812290630074025000000 = (134277104052134118650621759967099804281046961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082P00U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082P00AtanArgument_exact : q11EdgeS004G026082P00U / q11EdgeS004G026082Y = q11EdgeS004G026082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G026082P00U = N3.frac (10375659998139245033031) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10375659998139245033031 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (10375659998139245033031 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082P00U / q11EdgeS004G026082Y) = N3.frac (10375659998139245033031) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082P00AtanArgument = N3.frac (10375659998139245033031) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10375659998139245033031 : Int) * 5159727091150000000000 = (10375659998139245033031 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082P00U / q11EdgeS004G026082Y) = q11EdgeS004G026082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082P00LogK : Int := 2
def q11EdgeS004G026082P00LogDown : Rat := ((1020049166445 : Rat) / 1099511627776)
def q11EdgeS004G026082P00LogUp : Rat := ((510024583223 : Rat) / 549755813888)
def q11EdgeS004G026082P00LogY : Rat := ((-79462461331 : Rat) / 2119560794221)
theorem q11EdgeS004G026082P00LogK_exact : logRed q11EdgeS004G026082P00LogArgument = q11EdgeS004G026082P00LogK := by
  have hBridge1 : q11EdgeS004G026082P00LogArgument = N3.frac (134277104052134118650621759967099804281046961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14077051010502868335810528213713792707618641 : Int) * 134277104052134118650621759967099804281046961 + (-52238771420076481644725162272522593320491544 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082P00LogArgument.num = (134277104052134118650621759967099804281046961 : Int) ∧ q11EdgeS004G026082P00LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (14077051010502868335810528213713792707618641) (-52238771420076481644725162272522593320491544) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 134277104052134118650621759967099804281046961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (134277104052134118650621759967099804281046961 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 134277104052134118650621759967099804281046961 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (144737373556074030147063249162520296100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134277104052134118650621759967099804281046961 : Int) * 1 * (144737373556074030147063249162520296100000000 : Int) = (134277104052134118650621759967099804281046961 : Int) * 36184343389018507536765812290630074025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082P00LogArgument / pow2z (2 : Int)) = N3.frac (134277104052134118650621759967099804281046961) (144737373556074030147063249162520296100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (144737373556074030147063249162520296100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144737373556074030147063249162520296099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (134277104052134118650621759967099804281046961 : Int) * 3 ≤ (4 : Int) * 144737373556074030147063249162520296100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176118182067893764636387716748781771556859117 rfl
  have hBridge42 : (q11EdgeS004G026082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (144737373556074030147063249162520296100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144737373556074030147063249162520296099999999 rfl
  have hInt45 : (2 : Int) * 144737373556074030147063249162520296100000000 ≤ (134277104052134118650621759967099804281046961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113356565044254295657738781576258820643140883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G026082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 134277104052134118650621759967099804281046961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G026082P00LogDown_exact : rdn (q11EdgeS004G026082P00LogArgument / pow2z q11EdgeS004G026082P00LogK) = q11EdgeS004G026082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P00LogArgument = N3.frac (134277104052134118650621759967099804281046961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (144737373556074030147063249162520296100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134277104052134118650621759967099804281046961 : Int) * 1 * (144737373556074030147063249162520296100000000 : Int) = (134277104052134118650621759967099804281046961 : Int) * 36184343389018507536765812290630074025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P00LogArgument / pow2z q11EdgeS004G026082P00LogK) = N3.frac (134277104052134118650621759967099804281046961) (144737373556074030147063249162520296100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (144737373556074030147063249162520296100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1020049166445 : Int) * 144737373556074030147063249162520296100000000 ≤ (134277104052134118650621759967099804281046961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97410445988583862989685638705373110107988736 rfl
  have hInt18 : (134277104052134118650621759967099804281046961 : Int) * 1099511627776 < ((1020049166445 : Int)+1) * 144737373556074030147063249162520296100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47326927567490167157377610457147185992011263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082P00LogArgument / pow2z q11EdgeS004G026082P00LogK)) = N3.frac (1020049166445) 1099511627776 := root129_rdn_cert (1020049166445 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P00LogDown = N3.frac (1020049166445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1020049166445 : Int) * 1099511627776 = (1020049166445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082P00LogArgument / pow2z q11EdgeS004G026082P00LogK)) = q11EdgeS004G026082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P00LogUp_exact : rup (q11EdgeS004G026082P00LogArgument / pow2z q11EdgeS004G026082P00LogK) = q11EdgeS004G026082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P00LogArgument = N3.frac (134277104052134118650621759967099804281046961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (144737373556074030147063249162520296100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134277104052134118650621759967099804281046961 : Int) * 1 * (144737373556074030147063249162520296100000000 : Int) = (134277104052134118650621759967099804281046961 : Int) * 36184343389018507536765812290630074025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P00LogArgument / pow2z q11EdgeS004G026082P00LogK) = N3.frac (134277104052134118650621759967099804281046961) (144737373556074030147063249162520296100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (144737373556074030147063249162520296100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1020049166446 : Int)-1) * 144737373556074030147063249162520296100000000 < (134277104052134118650621759967099804281046961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97410445988583862989685638705373110107988735 rfl
  have hInt18 : (134277104052134118650621759967099804281046961 : Int) * 1099511627776 ≤ (1020049166446 : Int) * 144737373556074030147063249162520296100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47326927567490167157377610457147185992011264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082P00LogArgument / pow2z q11EdgeS004G026082P00LogK)) = N3.frac (1020049166446) 1099511627776 := root129_rup_cert (1020049166446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P00LogUp = N3.frac (510024583223) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1020049166446 : Int) * 549755813888 = (510024583223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082P00LogArgument / pow2z q11EdgeS004G026082P00LogK)) = q11EdgeS004G026082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P00LogY_exact : logCoordinate q11EdgeS004G026082P00LogDown = q11EdgeS004G026082P00LogY := by
  have hBridge1 : q11EdgeS004G026082P00LogDown = N3.frac (1020049166445) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1020049166445 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-79462461331 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082P00LogDown - (1 : Rat)) = N3.frac (-79462461331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1020049166445 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2119560794221 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082P00LogDown + (1 : Rat)) = N3.frac (2119560794221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-79462461331 : Int) * 1099511627776 * (2119560794221 : Int) = (-79462461331 : Int) * 1099511627776 * (2119560794221 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082P00LogDown - (1 : Rat)) / (q11EdgeS004G026082P00LogDown + (1 : Rat))) = N3.frac (-79462461331) (2119560794221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082P00LogDown = ((q11EdgeS004G026082P00LogDown - (1 : Rat)) / (q11EdgeS004G026082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082P00LogDown = N3.frac (-79462461331) (2119560794221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt23 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-79462461331 : Int) * 2119560794221 = (-79462461331 : Int) * 2119560794221 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082P00LogDown = q11EdgeS004G026082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082P00LogH0 : Rat := ((576730504302095099401598484117856780937840978703906076462089210112402238266678913812765200108849773856350691743080582690200548 : Rat) / 576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315)
def q11EdgeS004G026082P00LogH1 : Rat := ((42807786895609751253282231884238814112216900538762143028718538089873764476004018798303503111350864553 : Rat) / 128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715)
def q11EdgeS004G026082P00LogH2 : Rat := ((5718104340106948845641670101462128509305610061575199918723262100351980257568 : Rat) / 28561816201651594302087934178695971621624485214643486360868651476197082166115)
def q11EdgeS004G026082P00LogH3 : Rat := ((181844874362901694590708076644437118205196352293629 : Rat) / 1271522531514300489402580361184924171119100190694703)
def q11EdgeS004G026082P00LogH4 : Rat := ((4497704191748485946326300 : Rat) / 40432841643588806762971569)
def q11EdgeS004G026082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P00LogP1 : Rat := ((6314282760780670291561 : Rat) / 4492537960398756306996841)
def q11EdgeS004G026082P00LogP2 : Rat := ((39870166783091963527105037680845936747816721 : Rat) / 20182897325623817292104450177538478906652383979281)
def q11EdgeS004G026082P00LogP3 : Rat := ((251751506787927699520890232749096948315367477756070203713260991481 : Rat) / 90672432386195537466945822789511021021030111792519004320217941194276451321)
def q11EdgeS004G026082P00LogP4 : Rat := ((1589630199311569771416270044279971644326850573060650849293020369859401290621560207191841 : Rat) / 407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961)
def q11EdgeS004G026082P00LogP5 : Rat := ((10037374563529385947361628439033595226429040222462443120522414940386045676153918162699902740822330082530353801 : Rat) / 1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201)
def q11EdgeS004G026082P00LogP6 : Rat := ((63378821169992006567829248782833640071263291138531585986742438623916648291658225273085813607238653570774901624783123254459154573361 : Rat) / 8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041)
theorem q11EdgeS004G026082P00LogH6_exact : hsum (q11EdgeS004G026082P00LogY ^ 2) 6 0 = q11EdgeS004G026082P00LogH6 := by
  have hBridge1 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt2 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge6 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge8 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082P00LogH5_exact : hsum (q11EdgeS004G026082P00LogY ^ 2) 5 1 = q11EdgeS004G026082P00LogH5 := by
  have hBridge1 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt2 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge6 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge8 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6314282760780670291561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4492537960398756306996841 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH6)) = q11EdgeS004G026082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 5 0 q11EdgeS004G026082P00LogH6 q11EdgeS004G026082P00LogH5 q11EdgeS004G026082P00LogH6_exact hBridge32
theorem q11EdgeS004G026082P00LogH4_exact : hsum (q11EdgeS004G026082P00LogY ^ 2) 4 2 = q11EdgeS004G026082P00LogH4 := by
  have hBridge1 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt2 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge6 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge8 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P00LogH4 = N3.frac (4497704191748485946326300) (40432841643588806762971569) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6314282760780670291561 : Int) * (1 : Int) * (4492537960398756306996841 : Int) = (574025705525515481051 : Int) * 4492537960398756306996841 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH5) = N3.frac (574025705525515481051) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40432841643588806762971569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4492537960398756306996841 + (574025705525515481051 : Int) * 9) * (40432841643588806762971569 : Int) = (4497704191748485946326300 : Int) * 9 * 4492537960398756306996841 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH5)) = N3.frac (4497704191748485946326300) (40432841643588806762971569) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40432841643588806762971569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40432841643588806762971569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4497704191748485946326300 : Int) * 40432841643588806762971569 = (4497704191748485946326300 : Int) * 40432841643588806762971569 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH5)) = q11EdgeS004G026082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 4 1 q11EdgeS004G026082P00LogH5 q11EdgeS004G026082P00LogH4 q11EdgeS004G026082P00LogH5_exact hBridge32
theorem q11EdgeS004G026082P00LogH3_exact : hsum (q11EdgeS004G026082P00LogY ^ 2) 3 3 = q11EdgeS004G026082P00LogH3 := by
  have hBridge1 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt2 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge6 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge8 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P00LogH3 = N3.frac (181844874362901694590708076644437118205196352293629) (1271522531514300489402580361184924171119100190694703) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P00LogH4 = N3.frac (4497704191748485946326300) (40432841643588806762971569) := rfl
  have hInt19 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40432841643588806762971569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181646075930614355628940051597846310159871455813529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6314282760780670291561 : Int) * (4497704191748485946326300 : Int) * (181646075930614355628940051597846310159871455813529 : Int) = (28399776041048423109717863798686863617842354300 : Int) * 4492537960398756306996841 * 40432841643588806762971569 := rfl
  have hBridge23 : ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH4) = N3.frac (28399776041048423109717863798686863617842354300) (181646075930614355628940051597846310159871455813529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181646075930614355628940051597846310159871455813529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1271522531514300489402580361184924171119100190694703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181646075930614355628940051597846310159871455813529 + (28399776041048423109717863798686863617842354300 : Int) * 7) * (1271522531514300489402580361184924171119100190694703 : Int) = (181844874362901694590708076644437118205196352293629 : Int) * 7 * 181646075930614355628940051597846310159871455813529 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH4)) = N3.frac (181844874362901694590708076644437118205196352293629) (1271522531514300489402580361184924171119100190694703) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1271522531514300489402580361184924171119100190694703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1271522531514300489402580361184924171119100190694703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181844874362901694590708076644437118205196352293629 : Int) * 1271522531514300489402580361184924171119100190694703 = (181844874362901694590708076644437118205196352293629 : Int) * 1271522531514300489402580361184924171119100190694703 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH4)) = q11EdgeS004G026082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 3 2 q11EdgeS004G026082P00LogH4 q11EdgeS004G026082P00LogH3 q11EdgeS004G026082P00LogH4_exact hBridge32
theorem q11EdgeS004G026082P00LogH2_exact : hsum (q11EdgeS004G026082P00LogY ^ 2) 2 4 = q11EdgeS004G026082P00LogH2 := by
  have hBridge1 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt2 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge6 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge8 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P00LogH2 = N3.frac (5718104340106948845641670101462128509305610061575199918723262100351980257568) (28561816201651594302087934178695971621624485214643486360868651476197082166115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P00LogH3 = N3.frac (181844874362901694590708076644437118205196352293629) (1271522531514300489402580361184924171119100190694703) := rfl
  have hInt19 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1271522531514300489402580361184924171119100190694703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5712363240330318860417586835739194324324897042928697272173730295239416433223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6314282760780670291561 : Int) * (181844874362901694590708076644437118205196352293629 : Int) * (5712363240330318860417586835739194324324897042928697272173730295239416433223 : Int) = (1148219955325997044816653144586836996142603729300529309906361022512764869 : Int) * 4492537960398756306996841 * 1271522531514300489402580361184924171119100190694703 := rfl
  have hBridge23 : ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH3) = N3.frac (1148219955325997044816653144586836996142603729300529309906361022512764869) (5712363240330318860417586835739194324324897042928697272173730295239416433223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5712363240330318860417586835739194324324897042928697272173730295239416433223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28561816201651594302087934178695971621624485214643486360868651476197082166115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5712363240330318860417586835739194324324897042928697272173730295239416433223 + (1148219955325997044816653144586836996142603729300529309906361022512764869 : Int) * 5) * (28561816201651594302087934178695971621624485214643486360868651476197082166115 : Int) = (5718104340106948845641670101462128509305610061575199918723262100351980257568 : Int) * 5 * 5712363240330318860417586835739194324324897042928697272173730295239416433223 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH3)) = N3.frac (5718104340106948845641670101462128509305610061575199918723262100351980257568) (28561816201651594302087934178695971621624485214643486360868651476197082166115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28561816201651594302087934178695971621624485214643486360868651476197082166115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28561816201651594302087934178695971621624485214643486360868651476197082166115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5718104340106948845641670101462128509305610061575199918723262100351980257568 : Int) * 28561816201651594302087934178695971621624485214643486360868651476197082166115 = (5718104340106948845641670101462128509305610061575199918723262100351980257568 : Int) * 28561816201651594302087934178695971621624485214643486360868651476197082166115 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH3)) = q11EdgeS004G026082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 2 3 q11EdgeS004G026082P00LogH3 q11EdgeS004G026082P00LogH2 q11EdgeS004G026082P00LogH3_exact hBridge32
theorem q11EdgeS004G026082P00LogH1_exact : hsum (q11EdgeS004G026082P00LogY ^ 2) 1 5 = q11EdgeS004G026082P00LogH1 := by
  have hBridge1 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt2 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge6 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge8 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P00LogH1 = N3.frac (42807786895609751253282231884238814112216900538762143028718538089873764476004018798303503111350864553) (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P00LogH2 = N3.frac (5718104340106948845641670101462128509305610061575199918723262100351980257568) (28561816201651594302087934178695971621624485214643486360868651476197082166115) := rfl
  have hInt19 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28561816201651594302087934178695971621624485214643486360868651476197082166115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6314282760780670291561 : Int) * (5718104340106948845641670101462128509305610061575199918723262100351980257568 : Int) * (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 : Int) = (36105727659082437834604609920518963821452329498846084198770581574690451398976783596079326436783648 : Int) * 4492537960398756306996841 * 28561816201651594302087934178695971621624485214643486360868651476197082166115 := rfl
  have hBridge23 : ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH2) = N3.frac (36105727659082437834604609920518963821452329498846084198770581574690451398976783596079326436783648) (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 + (36105727659082437834604609920518963821452329498846084198770581574690451398976783596079326436783648 : Int) * 3) * (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 : Int) = (42807786895609751253282231884238814112216900538762143028718538089873764476004018798303503111350864553 : Int) * 3 * 128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH2)) = N3.frac (42807786895609751253282231884238814112216900538762143028718538089873764476004018798303503111350864553) (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42807786895609751253282231884238814112216900538762143028718538089873764476004018798303503111350864553 : Int) * 128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 = (42807786895609751253282231884238814112216900538762143028718538089873764476004018798303503111350864553 : Int) * 128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH2)) = q11EdgeS004G026082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 1 4 q11EdgeS004G026082P00LogH2 q11EdgeS004G026082P00LogH1 q11EdgeS004G026082P00LogH2_exact hBridge32
theorem q11EdgeS004G026082P00LogH0_exact : hsum (q11EdgeS004G026082P00LogY ^ 2) 0 6 = q11EdgeS004G026082P00LogH0 := by
  have hBridge1 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt2 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge6 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge8 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P00LogH0 = N3.frac (576730504302095099401598484117856780937840978703906076462089210112402238266678913812765200108849773856350691743080582690200548) (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P00LogH1 = N3.frac (42807786895609751253282231884238814112216900538762143028718538089873764476004018798303503111350864553) (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715) := rfl
  have hInt19 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6314282760780670291561 : Int) * (42807786895609751253282231884238814112216900538762143028718538089873764476004018798303503111350864553 : Int) * (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 : Int) = (270300470822121339503365209782745984794905405866077760582558830133552126333960045324010428687088444984208956359159929937233 : Int) * 4492537960398756306996841 * 128315043503852006446342881822954885445186344627789890833559302524897222073815126044122271354742242715 := rfl
  have hBridge23 : ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH1) = N3.frac (270300470822121339503365209782745984794905405866077760582558830133552126333960045324010428687088444984208956359159929937233) (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 + (270300470822121339503365209782745984794905405866077760582558830133552126333960045324010428687088444984208956359159929937233 : Int) * 1) * (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 : Int) = (576730504302095099401598484117856780937840978703906076462089210112402238266678913812765200108849773856350691743080582690200548 : Int) * 1 * 576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH1)) = N3.frac (576730504302095099401598484117856780937840978703906076462089210112402238266678913812765200108849773856350691743080582690200548) (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (576730504302095099401598484117856780937840978703906076462089210112402238266678913812765200108849773856350691743080582690200548 : Int) * 576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 = (576730504302095099401598484117856780937840978703906076462089210112402238266678913812765200108849773856350691743080582690200548 : Int) * 576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P00LogY ^ 2) * q11EdgeS004G026082P00LogH1)) = q11EdgeS004G026082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 0 5 q11EdgeS004G026082P00LogH1 q11EdgeS004G026082P00LogH0 q11EdgeS004G026082P00LogH1_exact hBridge32
theorem q11EdgeS004G026082P00LogP0_exact : (q11EdgeS004G026082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P00LogP0 := by
  have hBridge1 : q11EdgeS004G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082P00LogP1_exact : (q11EdgeS004G026082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P00LogP1 := by
  have hBridge1 : q11EdgeS004G026082P00LogP1 = N3.frac (6314282760780670291561) (4492537960398756306996841) := rfl
  have hBridge2 : q11EdgeS004G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt4 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge8 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge10 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6314282760780670291561 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 1 * 4492537960398756306996841 := rfl
  have hBridge15 : (q11EdgeS004G026082P00LogP0 * (q11EdgeS004G026082P00LogY ^ 2)) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6314282760780670291561 : Int) * 4492537960398756306996841 = (6314282760780670291561 : Int) * 4492537960398756306996841 := rfl
  have hBridge19 : (q11EdgeS004G026082P00LogP0 * (q11EdgeS004G026082P00LogY ^ 2)) = q11EdgeS004G026082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 0 q11EdgeS004G026082P00LogP0 q11EdgeS004G026082P00LogP1 q11EdgeS004G026082P00LogP0_exact hBridge19
theorem q11EdgeS004G026082P00LogP2_exact : (q11EdgeS004G026082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P00LogP2 := by
  have hBridge1 : q11EdgeS004G026082P00LogP2 = N3.frac (39870166783091963527105037680845936747816721) (20182897325623817292104450177538478906652383979281) := rfl
  have hBridge2 : q11EdgeS004G026082P00LogP1 = N3.frac (6314282760780670291561) (4492537960398756306996841) := rfl
  have hBridge3 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt4 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge8 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge10 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge9.trans hBridge8
  have hInt11 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20182897325623817292104450177538478906652383979281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6314282760780670291561 : Int) * (6314282760780670291561 : Int) * (20182897325623817292104450177538478906652383979281 : Int) = (39870166783091963527105037680845936747816721 : Int) * 4492537960398756306996841 * 4492537960398756306996841 := rfl
  have hBridge15 : (q11EdgeS004G026082P00LogP1 * (q11EdgeS004G026082P00LogY ^ 2)) = N3.frac (39870166783091963527105037680845936747816721) (20182897325623817292104450177538478906652383979281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20182897325623817292104450177538478906652383979281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20182897325623817292104450177538478906652383979281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39870166783091963527105037680845936747816721 : Int) * 20182897325623817292104450177538478906652383979281 = (39870166783091963527105037680845936747816721 : Int) * 20182897325623817292104450177538478906652383979281 := rfl
  have hBridge19 : (q11EdgeS004G026082P00LogP1 * (q11EdgeS004G026082P00LogY ^ 2)) = q11EdgeS004G026082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 1 q11EdgeS004G026082P00LogP1 q11EdgeS004G026082P00LogP2 q11EdgeS004G026082P00LogP1_exact hBridge19
theorem q11EdgeS004G026082P00LogP3_exact : (q11EdgeS004G026082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P00LogP3 := by
  have hBridge1 : q11EdgeS004G026082P00LogP3 = N3.frac (251751506787927699520890232749096948315367477756070203713260991481) (90672432386195537466945822789511021021030111792519004320217941194276451321) := rfl
  have hBridge2 : q11EdgeS004G026082P00LogP2 = N3.frac (39870166783091963527105037680845936747816721) (20182897325623817292104450177538478906652383979281) := rfl
  have hBridge3 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt4 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge8 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge10 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge9.trans hBridge8
  have hInt11 : (20182897325623817292104450177538478906652383979281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90672432386195537466945822789511021021030111792519004320217941194276451321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39870166783091963527105037680845936747816721 : Int) * (6314282760780670291561 : Int) * (90672432386195537466945822789511021021030111792519004320217941194276451321 : Int) = (251751506787927699520890232749096948315367477756070203713260991481 : Int) * 20182897325623817292104450177538478906652383979281 * 4492537960398756306996841 := rfl
  have hBridge15 : (q11EdgeS004G026082P00LogP2 * (q11EdgeS004G026082P00LogY ^ 2)) = N3.frac (251751506787927699520890232749096948315367477756070203713260991481) (90672432386195537466945822789511021021030111792519004320217941194276451321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90672432386195537466945822789511021021030111792519004320217941194276451321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (90672432386195537466945822789511021021030111792519004320217941194276451321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251751506787927699520890232749096948315367477756070203713260991481 : Int) * 90672432386195537466945822789511021021030111792519004320217941194276451321 = (251751506787927699520890232749096948315367477756070203713260991481 : Int) * 90672432386195537466945822789511021021030111792519004320217941194276451321 := rfl
  have hBridge19 : (q11EdgeS004G026082P00LogP2 * (q11EdgeS004G026082P00LogY ^ 2)) = q11EdgeS004G026082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 2 q11EdgeS004G026082P00LogP2 q11EdgeS004G026082P00LogP3 q11EdgeS004G026082P00LogP2_exact hBridge19
theorem q11EdgeS004G026082P00LogP4_exact : (q11EdgeS004G026082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P00LogP4 := by
  have hBridge1 : q11EdgeS004G026082P00LogP4 = N3.frac (1589630199311569771416270044279971644326850573060650849293020369859401290621560207191841) (407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961) := rfl
  have hBridge2 : q11EdgeS004G026082P00LogP3 = N3.frac (251751506787927699520890232749096948315367477756070203713260991481) (90672432386195537466945822789511021021030111792519004320217941194276451321) := rfl
  have hBridge3 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt4 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge8 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge10 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge9.trans hBridge8
  have hInt11 : (90672432386195537466945822789511021021030111792519004320217941194276451321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (251751506787927699520890232749096948315367477756070203713260991481 : Int) * (6314282760780670291561 : Int) * (407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961 : Int) = (1589630199311569771416270044279971644326850573060650849293020369859401290621560207191841 : Int) * 90672432386195537466945822789511021021030111792519004320217941194276451321 * 4492537960398756306996841 := rfl
  have hBridge15 : (q11EdgeS004G026082P00LogP3 * (q11EdgeS004G026082P00LogY ^ 2)) = N3.frac (1589630199311569771416270044279971644326850573060650849293020369859401290621560207191841) (407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1589630199311569771416270044279971644326850573060650849293020369859401290621560207191841 : Int) * 407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961 = (1589630199311569771416270044279971644326850573060650849293020369859401290621560207191841 : Int) * 407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961 := rfl
  have hBridge19 : (q11EdgeS004G026082P00LogP3 * (q11EdgeS004G026082P00LogY ^ 2)) = q11EdgeS004G026082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 3 q11EdgeS004G026082P00LogP3 q11EdgeS004G026082P00LogP4 q11EdgeS004G026082P00LogP3_exact hBridge19
theorem q11EdgeS004G026082P00LogP5_exact : (q11EdgeS004G026082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P00LogP5 := by
  have hBridge1 : q11EdgeS004G026082P00LogP5 = N3.frac (10037374563529385947361628439033595226429040222462443120522414940386045676153918162699902740822330082530353801) (1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201) := rfl
  have hBridge2 : q11EdgeS004G026082P00LogP4 = N3.frac (1589630199311569771416270044279971644326850573060650849293020369859401290621560207191841) (407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961) := rfl
  have hBridge3 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt4 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge8 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge10 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge9.trans hBridge8
  have hInt11 : (407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1589630199311569771416270044279971644326850573060650849293020369859401290621560207191841 : Int) * (6314282760780670291561 : Int) * (1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201 : Int) = (10037374563529385947361628439033595226429040222462443120522414940386045676153918162699902740822330082530353801 : Int) * 407349344456673036337596450231602810937099506754888542328759690555229276424809923949594512237276961 * 4492537960398756306996841 := rfl
  have hBridge15 : (q11EdgeS004G026082P00LogP4 * (q11EdgeS004G026082P00LogY ^ 2)) = N3.frac (10037374563529385947361628439033595226429040222462443120522414940386045676153918162699902740822330082530353801) (1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10037374563529385947361628439033595226429040222462443120522414940386045676153918162699902740822330082530353801 : Int) * 1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201 = (10037374563529385947361628439033595226429040222462443120522414940386045676153918162699902740822330082530353801 : Int) * 1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201 := rfl
  have hBridge19 : (q11EdgeS004G026082P00LogP4 * (q11EdgeS004G026082P00LogY ^ 2)) = q11EdgeS004G026082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 4 q11EdgeS004G026082P00LogP4 q11EdgeS004G026082P00LogP5 q11EdgeS004G026082P00LogP4_exact hBridge19
theorem q11EdgeS004G026082P00LogP6_exact : (q11EdgeS004G026082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P00LogP6 := by
  have hBridge1 : q11EdgeS004G026082P00LogP6 = N3.frac (63378821169992006567829248782833640071263291138531585986742438623916648291658225273085813607238653570774901624783123254459154573361) (8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041) := rfl
  have hBridge2 : q11EdgeS004G026082P00LogP5 = N3.frac (10037374563529385947361628439033595226429040222462443120522414940386045676153918162699902740822330082530353801) (1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201) := rfl
  have hBridge3 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hInt4 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge8 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge10 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge9.trans hBridge8
  have hInt11 : (1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10037374563529385947361628439033595226429040222462443120522414940386045676153918162699902740822330082530353801 : Int) * (6314282760780670291561 : Int) * (8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041 : Int) = (63378821169992006567829248782833640071263291138531585986742438623916648291658225273085813607238653570774901624783123254459154573361 : Int) * 1830032393115152311308238472724044555406495470787428567306370321531011702032841123071241872000516461623385659640385469080201 * 4492537960398756306996841 := rfl
  have hBridge15 : (q11EdgeS004G026082P00LogP5 * (q11EdgeS004G026082P00LogY ^ 2)) = N3.frac (63378821169992006567829248782833640071263291138531585986742438623916648291658225273085813607238653570774901624783123254459154573361) (8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63378821169992006567829248782833640071263291138531585986742438623916648291658225273085813607238653570774901624783123254459154573361 : Int) * 8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041 = (63378821169992006567829248782833640071263291138531585986742438623916648291658225273085813607238653570774901624783123254459154573361 : Int) * 8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041 := rfl
  have hBridge19 : (q11EdgeS004G026082P00LogP5 * (q11EdgeS004G026082P00LogY ^ 2)) = q11EdgeS004G026082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00LogY ^ 2) 5 q11EdgeS004G026082P00LogP5 q11EdgeS004G026082P00LogP6 q11EdgeS004G026082P00LogP5_exact hBridge19
def q11EdgeS004G026082P00LogPositive : QI := ⟨((720883299609 : Rat) / 549755813888), ((360441649805 : Rat) / 274877906944)⟩
theorem q11EdgeS004G026082P00LogPositive_exact : logPos q11EdgeS004G026082P00LogArgument q11EdgeS004G026082P00LogK = q11EdgeS004G026082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082P00LogArgument q11EdgeS004G026082P00LogK q11EdgeS004G026082P00LogDown q11EdgeS004G026082P00LogUp q11EdgeS004G026082P00LogY q11EdgeS004G026082P00LogH0 q11EdgeS004G026082P00LogP6 q11EdgeS004G026082P00LogPositive
    q11EdgeS004G026082P00LogDown_exact q11EdgeS004G026082P00LogUp_exact q11EdgeS004G026082P00LogY_exact q11EdgeS004G026082P00LogH0_exact q11EdgeS004G026082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P00LogDown = N3.frac (1020049166445) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P00LogUp = N3.frac (510024583223) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P00LogY = N3.frac (-79462461331) (2119560794221) := rfl
  have hBridge7 : q11EdgeS004G026082P00LogH0 = N3.frac (576730504302095099401598484117856780937840978703906076462089210112402238266678913812765200108849773856350691743080582690200548) (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315) := rfl
  have hBridge8 : q11EdgeS004G026082P00LogP6 = N3.frac (63378821169992006567829248782833640071263291138531585986742438623916648291658225273085813607238653570774901624783123254459154573361) (8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1020049166445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020049166444 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2119560794221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2119560794220 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-79462461331 : Int) * 1 < (0 : Int) * 2119560794221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79462461330 rfl
  have hBridge16 : q11EdgeS004G026082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082P00LogY) = N3.frac (79462461331) (2119560794221) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-79462461331) (2119560794221))
  have hInt18 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-79462461331 : Int) * (576730504302095099401598484117856780937840978703906076462089210112402238266678913812765200108849773856350691743080582690200548 : Int) * (1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 : Int) = (-45828425396513360978484120783803412101869326684886331099524693146029097021783821654639936487831952145948361591409641788837008998085009388 : Int) * 2119560794221 * 576460203831272978062095118908074034953046073298039998701506651282268686140344953767441189680162685411366482786721422760263315 := rfl
  have hBridge22 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0) = N3.frac (-45828425396513360978484120783803412101869326684886331099524693146029097021783821654639936487831952145948361591409641788837008998085009388) (1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-45828425396513360978484120783803412101869326684886331099524693146029097021783821654639936487831952145948361591409641788837008998085009388 : Int) * (1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 : Int) = (-91656850793026721956968241567606824203738653369772662199049386292058194043567643309279872975663904291896723182819283577674017996170018776 : Int) * 1 * 1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) = N3.frac (-91656850793026721956968241567606824203738653369772662199049386292058194043567643309279872975663904291896723182819283577674017996170018776) (1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17425947863120187235855039650186194160010278868624620440399825548866981771520622159609399054612931890189757656434610768934419747657568369014320329377597187108061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79462461331 : Int) * (63378821169992006567829248782833640071263291138531585986742438623916648291658225273085813607238653570774901624783123254459154573361 : Int) * (17425947863120187235855039650186194160010278868624620440399825548866981771520622159609399054612931890189757656434610768934419747657568369014320329377597187108061 : Int) = (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491 : Int) * 2119560794221 * 8221489994829201368497187888515131515802341644762609690405175897628647068730735900477269547290680505122853892910070527847900059338039659880882645041 := rfl
  have hBridge32 : ((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) = N3.frac (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491) (17425947863120187235855039650186194160010278868624620440399825548866981771520622159609399054612931890189757656434610768934419747657568369014320329377597187108061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2119560794221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-79462461331 : Int) * (-79462461331 : Int) * (4492537960398756306996841 : Int) = (6314282760780670291561 : Int) * 2119560794221 * 2119560794221 := rfl
  have hBridge37 : (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) = N3.frac (6314282760780670291561) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082P00LogY ^ 2) = (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogY) := pow_two q11EdgeS004G026082P00LogY
  have hBridge39 : (q11EdgeS004G026082P00LogY ^ 2) = N3.frac (6314282760780670291561) (4492537960398756306996841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4492537960398756306996841 - (6314282760780670291561 : Int) * 1) * (4492537960398756306996841 : Int) = (4486223677637975636705280 : Int) * 1 * 4492537960398756306996841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2)) = N3.frac (4486223677637975636705280) (4492537960398756306996841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17425947863120187235855039650186194160010278868624620440399825548866981771520622159609399054612931890189757656434610768934419747657568369014320329377597187108061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4492537960398756306996841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17401455613271151765763983361891049398484051040690160205890561462830930766575269790310372561645600011162313452453694837448618645875985212097313654511519011962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4486223677637975636705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491 : Int) * 4492537960398756306996841 * (17401455613271151765763983361891049398484051040690160205890561462830930766575269790310372561645600011162313452453694837448618645875985212097313654511519011962880 : Int) = (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491 : Int) * 17425947863120187235855039650186194160010278868624620440399825548866981771520622159609399054612931890189757656434610768934419747657568369014320329377597187108061 * (4486223677637975636705280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))) = N3.frac (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491) (17401455613271151765763983361891049398484051040690160205890561462830930766575269790310372561645600011162313452453694837448618645875985212097313654511519011962880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17401455613271151765763983361891049398484051040690160205890561462830930766575269790310372561645600011162313452453694837448618645875985212097313654511519011962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8700727806635575882881991680945524699242025520345080102945280731415465383287634895155186280822800005581156726226847418724309322937992606048656827255759505981440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491 : Int) * (8700727806635575882881991680945524699242025520345080102945280731415465383287634895155186280822800005581156726226847418724309322937992606048656827255759505981440 : Int) = (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491 : Int) * 1 * 17401455613271151765763983361891049398484051040690160205890561462830930766575269790310372561645600011162313452453694837448618645875985212097313654511519011962880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2)))) = N3.frac (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491) (8700727806635575882881991680945524699242025520345080102945280731415465383287634895155186280822800005581156726226847418724309322937992606048656827255759505981440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G026082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G026082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G026082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((510024583223 : Int) * 1099511627776 - (1020049166445 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G026082P00LogUp - q11EdgeS004G026082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1020049166445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1020049166445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1020049166445 : Int) = (1 : Int) * 1099511627776 * (1020049166445 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082P00LogUp - q11EdgeS004G026082P00LogDown) / q11EdgeS004G026082P00LogDown) = N3.frac (1) (1020049166445) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8700727806635575882881991680945524699242025520345080102945280731415465383287634895155186280822800005581156726226847418724309322937992606048656827255759505981440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-91656850793026721956968241567606824203738653369772662199049386292058194043567643309279872975663904291896723182819283577674017996170018776 : Int) * 8700727806635575882881991680945524699242025520345080102945280731415465383287634895155186280822800005581156726226847418724309322937992606048656827255759505981440 - (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491 : Int) * 1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615) * (182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240 : Int) = (-13706437808180251581765272037936973854889663268673704262825868433597105467164225671442010583079471360423579270228072740053734392092876557041873117600633315217887 : Int) * 1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 * 8700727806635575882881991680945524699242025520345080102945280731415465383287634895155186280822800005581156726226847418724309322937992606048656827255759505981440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))))) = N3.frac (-13706437808180251581765272037936973854889663268673704262825868433597105467164225671442010583079471360423579270228072740053734392092876557041873117600633315217887) (182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13706437808180251581765272037936973854889663268673704262825868433597105467164225671442010583079471360423579270228072740053734392092876557041873117600633315217887 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240) * (17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 : Int) = (22849152565703996532165336965482044663357503169725646882243820176367571517394976256286365521156550246431647220839312412174600729837412341000912145056826969165676388194588879441 : Int) * 182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))))) + ((q11EdgeS004G026082P00LogK : Rat) * L2.lo)) = N3.frac (22849152565703996532165336965482044663357503169725646882243820176367571517394976256286365521156550246431647220839312412174600729837412341000912145056826969165676388194588879441) (17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8700727806635575882881991680945524699242025520345080102945280731415465383287634895155186280822800005581156726226847418724309322937992606048656827255759505981440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36543056787869418708104365059971203736816507185449336432370179071944954609808066559651782379455760023440858250152759158642099156339568945404358674474189925122048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-91656850793026721956968241567606824203738653369772662199049386292058194043567643309279872975663904291896723182819283577674017996170018776 : Int) * 8700727806635575882881991680945524699242025520345080102945280731415465383287634895155186280822800005581156726226847418724309322937992606048656827255759505981440 + (5036237126424853999475229710016696940768731356415361115593622507809617516643018935630668378809875131056205692064658002868867443604650265203491 : Int) * 1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615) * (36543056787869418708104365059971203736816507185449336432370179071944954609808066559651782379455760023440858250152759158642099156339568945404358674474189925122048 : Int) = (-2741287561636050274048662545618621175386003089594486550107830292830387722446416068687614976814535212787101472042663447138619065075448087309888097241064435334253 : Int) * 1221842447469412500458750239688044835814546449562799040490391246501159504450347725278227174129394730459004112356322584178418818020490302615 * 8700727806635575882881991680945524699242025520345080102945280731415465383287634895155186280822800005581156726226847418724309322937992606048656827255759505981440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))))) = N3.frac (-2741287561636050274048662545618621175386003089594486550107830292830387722446416068687614976814535212787101472042663447138619065075448087309888097241064435334253) (36543056787869418708104365059971203736816507185449336432370179071944954609808066559651782379455760023440858250152759158642099156339568945404358674474189925122048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36543056787869418708104365059971203736816507185449336432370179071944954609808066559651782379455760023440858250152759158642099156339568945404358674474189925122048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1020049166445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2741287561636050274048662545618621175386003089594486550107830292830387722446416068687614976814535212787101472042663447138619065075448087309888097241064435334253 : Int) * 1020049166445 + (1 : Int) * 36543056787869418708104365059971203736816507185449336432370179071944954609808066559651782379455760023440858250152759158642099156339568945404358674474189925122048) * (182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240 : Int) = (-13706437808001127373136258660046465500559077803189323066590090843279357143868401469916792838260691740906370374115101718464724893449858562121229924238676646080033 : Int) * 36543056787869418708104365059971203736816507185449336432370179071944954609808066559651782379455760023440858250152759158642099156339568945404358674474189925122048 * 1020049166445 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))))) + ((q11EdgeS004G026082P00LogUp - q11EdgeS004G026082P00LogDown) / q11EdgeS004G026082P00LogDown)) = N3.frac (-13706437808001127373136258660046465500559077803189323066590090843279357143868401469916792838260691740906370374115101718464724893449858562121229924238676646080033) (182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13706437808001127373136258660046465500559077803189323066590090843279357143868401469916792838260691740906370374115101718464724893449858562121229924238676646080033 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240) * (17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 : Int) = (22849152565721079147921795624250622481408996730143212536388483287307764854608447286735724202922760829652484501103931154337631171230744401481703636081354743842180293180468958639 : Int) * 182715283939347093540521825299856018684082535927246682161850895359724773049040332798258911897278800117204291250763795793210495781697844727021793372370949625610240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))))) + ((q11EdgeS004G026082P00LogUp - q11EdgeS004G026082P00LogDown) / q11EdgeS004G026082P00LogDown)) + ((q11EdgeS004G026082P00LogK : Rat) * L2.hi)) = N3.frac (22849152565721079147921795624250622481408996730143212536388483287307764854608447286735724202922760829652484501103931154337631171230744401481703636081354743842180293180468958639) (17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1441766599218 : Int) * 17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 ≤ (22849152565703996532165336965482044663357503169725646882243820176367571517394976256286365521156550246431647220839312412174600729837412341000912145056826969165676388194588879441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4270854961288035966342898823954484133838229791000982912883662262774936228150389008199745915547185563668408067644477434964691879574478594581515215239941379880888669281730953216 rfl
  have hInt115 : (22849152565703996532165336965482044663357503169725646882243820176367571517394976256286365521156550246431647220839312412174600729837412341000912145056826969165676388194588879441 : Int) * 1099511627776 < ((1441766599218 : Int)+1) * 17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13154232389495034935577593853720383370670984221836110646557989592667566084418307280696710983836244928466095416200641640162957025387855535421631277944238844119111330718269046783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))))) + ((q11EdgeS004G026082P00LogK : Rat) * L2.lo))) = N3.frac (1441766599218) 1099511627776 := root129_rdn_cert (1441766599218 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1441766599220 : Int)-1) * 17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 < (22849152565721079147921795624250622481408996730143212536388483287307764854608447286735724202922760829652484501103931154337631171230744401481703636081354743842180293180468958639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5628302267560770552311138552603657832028430430112667446434060391065642599976117643347058048504865976909577799510602145259346266335277941806996198341521547726336844206507556863 rfl
  have hInt119 : (22849152565721079147921795624250622481408996730143212536388483287307764854608447286735724202922760829652484501103931154337631171230744401481703636081354743842180293180468958639 : Int) * 1099511627776 ≤ (1441766599220 : Int) * 17425087350783070901920492677674867504509214012837093559441651855442502312568696288896456899383430492134503483845119075127648904962334130003146493184180224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11796785083222300349609354125071209672480783582724426113007591464376859712592578645549398850878564515224925684334516929868302638627056188196150294842658676273663155793492443136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))))) + ((q11EdgeS004G026082P00LogUp - q11EdgeS004G026082P00LogDown) / q11EdgeS004G026082P00LogDown)) + ((q11EdgeS004G026082P00LogK : Rat) * L2.hi))) = N3.frac (1441766599220) 1099511627776 := root129_rup_cert (1441766599220 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082P00LogPositive.lo = N3.frac (720883299609) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G026082P00LogPositive.hi = N3.frac (360441649805) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1441766599218 : Int) * 549755813888 = (720883299609 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))))) + ((q11EdgeS004G026082P00LogK : Rat) * L2.lo))) = q11EdgeS004G026082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1441766599220 : Int) * 274877906944 = (360441649805 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082P00LogY * q11EdgeS004G026082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P00LogY) * q11EdgeS004G026082P00LogP6) / ((1 : Rat) - (q11EdgeS004G026082P00LogY ^ 2))))) + ((q11EdgeS004G026082P00LogUp - q11EdgeS004G026082P00LogDown) / q11EdgeS004G026082P00LogDown)) + ((q11EdgeS004G026082P00LogK : Rat) * L2.hi))) = q11EdgeS004G026082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082P00LogValue : QI := ⟨((720883299609 : Rat) / 549755813888), ((360441649805 : Rat) / 274877906944)⟩
theorem q11EdgeS004G026082P00LogValue_exact : logI q11EdgeS004G026082P00LogArgument = q11EdgeS004G026082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082P00LogArgument q11EdgeS004G026082P00LogK q11EdgeS004G026082P00LogPositive q11EdgeS004G026082P00LogValue q11EdgeS004G026082P00LogK_exact q11EdgeS004G026082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P00LogArgument = N3.frac (134277104052134118650621759967099804281046961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (134277104052134118650621759967099804281046961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134277104052134118650621759967099804281046960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P00LogPositive.lo = N3.frac (720883299609) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G026082P00LogPositive.hi = N3.frac (360441649805) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G026082P00LogValue.lo = N3.frac (720883299609) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G026082P00LogValue.hi = N3.frac (360441649805) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (720883299609 : Int) * 549755813888 = (720883299609 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G026082P00LogPositive.lo = q11EdgeS004G026082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (360441649805 : Int) * 274877906944 = (360441649805 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G026082P00LogPositive.hi = q11EdgeS004G026082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082P00AtanMagnitude : Rat := ((10375659998139245033031 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082P00AtanReduced : Rat := ((5159727091150000000000 : Rat) / 10375659998139245033031)
def q11EdgeS004G026082P00AtanRatio : Rat := ((-56205815839245033031 : Rat) / 25911047087428490066062)
def q11EdgeS004G026082P00AtanDown : Rat := ((-2385042483 : Rat) / 1099511627776)
def q11EdgeS004G026082P00AtanUp : Rat := ((-1192521241 : Rat) / 549755813888)
def q11EdgeS004G026082P00AtanIndex : Nat := 2
theorem q11EdgeS004G026082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082P00AtanArgument = q11EdgeS004G026082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082P00AtanArgument = N3.frac (10375659998139245033031) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (10375659998139245033031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10375659998139245033031 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P00AtanMagnitude = N3.frac (10375659998139245033031) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10375659998139245033031 : Int) * 5159727091150000000000 = (10375659998139245033031 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082P00AtanArgument = q11EdgeS004G026082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082P00AtanMagnitude = q11EdgeS004G026082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G026082P00AtanMagnitude = N3.frac (10375659998139245033031) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (10375659998139245033031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5215932906989245033030 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (10375659998139245033031 : Int) = (5159727091150000000000 : Int) * 1 * (10375659998139245033031 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082P00AtanMagnitude) = N3.frac (5159727091150000000000) (10375659998139245033031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082P00AtanReduced = N3.frac (5159727091150000000000) (10375659998139245033031) := rfl
  have hInt14 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 10375659998139245033031 = (5159727091150000000000 : Int) * 10375659998139245033031 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082P00AtanMagnitude) = q11EdgeS004G026082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082P00AtanIndex_exact : atIdx q11EdgeS004G026082P00AtanReduced = q11EdgeS004G026082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G026082P00AtanReduced = N3.frac (5159727091150000000000) (10375659998139245033031) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10375659998139245033031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10375659998139245033030 rfl
  have hInt12 : (1 : Int) * 10375659998139245033031 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30902156731060754966969 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (10375659998139245033031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10375659998139245033030 rfl
  have hInt24 : (3 : Int) * 10375659998139245033031 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10150836734782264900907 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10375659998139245033031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10375659998139245033030 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5159727091150000000000 : Int) * 8 < (5 : Int) * 10375659998139245033031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10600483261496225165154 rfl
  have hBridge37 : q11EdgeS004G026082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G026082P00AtanIndex]
theorem q11EdgeS004G026082P00AtanRatio_exact : (q11EdgeS004G026082P00AtanReduced - (q11EdgeS004G026082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082P00AtanReduced * ((q11EdgeS004G026082P00AtanIndex : Rat) / 4)) = q11EdgeS004G026082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G026082P00AtanReduced = N3.frac (5159727091150000000000) (10375659998139245033031) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G026082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G026082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20751319996278490066062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 2 - (1 : Int) * 10375659998139245033031) * (20751319996278490066062 : Int) = (-56205815839245033031 : Int) * 10375659998139245033031 * 2 := rfl
  have hBridge16 : (q11EdgeS004G026082P00AtanReduced - ((q11EdgeS004G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-56205815839245033031) (20751319996278490066062) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (1 : Int) * (10375659998139245033031 : Int) = (2579863545575000000000 : Int) * 10375659998139245033031 * 2 := rfl
  have hBridge22 : (q11EdgeS004G026082P00AtanReduced * ((q11EdgeS004G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2579863545575000000000) (10375659998139245033031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10375659998139245033031 + (2579863545575000000000 : Int) * 1) * (10375659998139245033031 : Int) = (12955523543714245033031 : Int) * 1 * 10375659998139245033031 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082P00AtanReduced * ((q11EdgeS004G026082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12955523543714245033031) (10375659998139245033031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20751319996278490066062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10375659998139245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25911047087428490066062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12955523543714245033031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-56205815839245033031 : Int) * 10375659998139245033031 * (25911047087428490066062 : Int) = (-56205815839245033031 : Int) * 20751319996278490066062 * (12955523543714245033031 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P00AtanReduced - ((q11EdgeS004G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P00AtanReduced * ((q11EdgeS004G026082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-56205815839245033031) (25911047087428490066062) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082P00AtanRatio = N3.frac (-56205815839245033031) (25911047087428490066062) := rfl
  have hInt35 : (25911047087428490066062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25911047087428490066062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-56205815839245033031 : Int) * 25911047087428490066062 = (-56205815839245033031 : Int) * 25911047087428490066062 := rfl
  have hBridge38 : ((q11EdgeS004G026082P00AtanReduced - ((q11EdgeS004G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P00AtanReduced * ((q11EdgeS004G026082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082P00AtanDown_exact : rdn q11EdgeS004G026082P00AtanRatio = q11EdgeS004G026082P00AtanDown := by
  have hBridge1 : q11EdgeS004G026082P00AtanRatio = N3.frac (-56205815839245033031) (25911047087428490066062) := rfl
  have hInt2 : 0 < (25911047087428490066062 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-2385042483 : Int) * 25911047087428490066062 ≤ (-56205815839245033031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18643974221263649442890 rfl
  have hInt4 : (-56205815839245033031 : Int) * 1099511627776 < ((-2385042483 : Int)+1) * 25911047087428490066062 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7267072866164840623171 rfl
  have hBridge5 : (rdn q11EdgeS004G026082P00AtanRatio) = N3.frac (-2385042483) 1099511627776 := root129_rdn_cert (-2385042483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2385042483 : Int) * 1099511627776 = (-2385042483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082P00AtanRatio) = q11EdgeS004G026082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082P00AtanUp_exact : rup q11EdgeS004G026082P00AtanRatio = q11EdgeS004G026082P00AtanUp := by
  have hBridge1 : q11EdgeS004G026082P00AtanRatio = N3.frac (-56205815839245033031) (25911047087428490066062) := rfl
  have hInt2 : 0 < (25911047087428490066062 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-2385042482 : Int)-1) * 25911047087428490066062 < (-56205815839245033031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18643974221263649442889 rfl
  have hInt4 : (-56205815839245033031 : Int) * 1099511627776 ≤ (-2385042482 : Int) * 25911047087428490066062 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7267072866164840623172 rfl
  have hBridge5 : (rup q11EdgeS004G026082P00AtanRatio) = N3.frac (-2385042482) 1099511627776 := root129_rup_cert (-2385042482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P00AtanUp = N3.frac (-1192521241) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2385042482 : Int) * 549755813888 = (-1192521241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082P00AtanRatio) = q11EdgeS004G026082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082P00AtanH0 : Rat := ((994164643765539764054670513942300663731676396590766644364712729963469924311595717584360807074187078157176439450673923862277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G026082P00AtanH1 : Rat := ((822352687152983295949353991413985062968128575299406648128485320232370013025996283661235698095170441 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G026082P00AtanH2 : Rat := ((136046766739061504116583810650114238570189832373603283358322709917877800757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G026082P00AtanH3 : Rat := ((16076459175277200519353832288233673947607847487991 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G026082P00AtanH4 : Rat := ((13298132819912109488520335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G026082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P00AtanP1 : Rat := ((5688427645714805289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G026082P00AtanP2 : Rat := ((32358209080532482358990575411182373521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G026082P00AtanP3 : Rat := ((184067331099520822964689248789932715678638898381384352569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G026082P00AtanP4 : Rat := ((1047053694899454797407540851271728592832775200646236813408073444363161937441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G026082P00AtanP5 : Rat := ((5956089184613893683982052322244268023379501287755870560577157939276376797882380346091313925449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G026082P00AtanP6 : Rat := ((33880782378100625533972108741884808247996396584628837282498959594810920460093804786993707299193282308475296899761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G026082P00AtanH6_exact : hsum (-q11EdgeS004G026082P00AtanDown ^ 2) 6 0 = q11EdgeS004G026082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge8 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (-5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082P00AtanH5_exact : hsum (-q11EdgeS004G026082P00AtanDown ^ 2) 5 1 = q11EdgeS004G026082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge8 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (-5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5688427645714805289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH6)) = q11EdgeS004G026082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P00AtanDown ^ 2) 5 0 q11EdgeS004G026082P00AtanH6 q11EdgeS004G026082P00AtanH5 q11EdgeS004G026082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d111391fcad5eba3 : q11EdgeS004G026082P00AtanH4 = N3.frac (13298132819912109488520335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanH4_exact : hsum (-q11EdgeS004G026082P00AtanDown ^ 2) 4 2 = q11EdgeS004G026082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge8 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (-5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P00AtanH4 = N3.frac (13298132819912109488520335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d111391fcad5eba3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5688427645714805289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5688427645714805289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH5) = N3.frac (-5688427645714805289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5688427645714805289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298132819912109488520335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH5)) = N3.frac (13298132819912109488520335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298132819912109488520335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298132819912109488520335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH5)) = q11EdgeS004G026082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P00AtanDown ^ 2) 4 1 q11EdgeS004G026082P00AtanH5 q11EdgeS004G026082P00AtanH4 q11EdgeS004G026082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b0ed81997c7b555 : q11EdgeS004G026082P00AtanH3 = N3.frac (16076459175277200519353832288233673947607847487991) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanH3_exact : hsum (-q11EdgeS004G026082P00AtanDown ^ 2) 3 3 = q11EdgeS004G026082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge8 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (-5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P00AtanH3 = N3.frac (16076459175277200519353832288233673947607847487991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b0ed81997c7b555
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P00AtanH4 = N3.frac (13298132819912109488520335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d111391fcad5eba3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5688427645714805289 : Int) * (13298132819912109488520335 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8405051818797269528695949348466943915783535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH4) = N3.frac (-8405051818797269528695949348466943915783535) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8405051818797269528695949348466943915783535 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076459175277200519353832288233673947607847487991 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH4)) = N3.frac (16076459175277200519353832288233673947607847487991) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076459175277200519353832288233673947607847487991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076459175277200519353832288233673947607847487991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH4)) = q11EdgeS004G026082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P00AtanDown ^ 2) 3 2 q11EdgeS004G026082P00AtanH4 q11EdgeS004G026082P00AtanH3 q11EdgeS004G026082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_65c1d1a28c569784 : q11EdgeS004G026082P00AtanH2 = N3.frac (136046766739061504116583810650114238570189832373603283358322709917877800757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanH2_exact : hsum (-q11EdgeS004G026082P00AtanDown ^ 2) 2 4 = q11EdgeS004G026082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge8 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (-5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P00AtanH2 = N3.frac (136046766739061504116583810650114238570189832373603283358322709917877800757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65c1d1a28c569784
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P00AtanH3 = N3.frac (16076459175277200519353832288233673947607847487991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b0ed81997c7b555
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5688427645714805289 : Int) * (16076459175277200519353832288233673947607847487991 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-91449774817852266019381418097429705285537163875283408193516330784399 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH3) = N3.frac (-91449774817852266019381418097429705285537163875283408193516330784399) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-91449774817852266019381418097429705285537163875283408193516330784399 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046766739061504116583810650114238570189832373603283358322709917877800757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH3)) = N3.frac (136046766739061504116583810650114238570189832373603283358322709917877800757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046766739061504116583810650114238570189832373603283358322709917877800757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046766739061504116583810650114238570189832373603283358322709917877800757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH3)) = q11EdgeS004G026082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P00AtanDown ^ 2) 2 3 q11EdgeS004G026082P00AtanH3 q11EdgeS004G026082P00AtanH2 q11EdgeS004G026082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_325e6e7b74cbd47d : q11EdgeS004G026082P00AtanH1 = N3.frac (822352687152983295949353991413985062968128575299406648128485320232370013025996283661235698095170441) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanH1_exact : hsum (-q11EdgeS004G026082P00AtanDown ^ 2) 1 5 = q11EdgeS004G026082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge8 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (-5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P00AtanH1 = N3.frac (822352687152983295949353991413985062968128575299406648128485320232370013025996283661235698095170441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_325e6e7b74cbd47d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P00AtanH2 = N3.frac (136046766739061504116583810650114238570189832373603283358322709917877800757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65c1d1a28c569784
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5688427645714805289 : Int) * (136046766739061504116583810650114238570189832373603283358322709917877800757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-773892189028590909788487097500384637555269301556100375232926394860466516776032534901791803773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH2) = N3.frac (-773892189028590909788487097500384637555269301556100375232926394860466516776032534901791803773) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-773892189028590909788487097500384637555269301556100375232926394860466516776032534901791803773 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822352687152983295949353991413985062968128575299406648128485320232370013025996283661235698095170441 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH2)) = N3.frac (822352687152983295949353991413985062968128575299406648128485320232370013025996283661235698095170441) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822352687152983295949353991413985062968128575299406648128485320232370013025996283661235698095170441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822352687152983295949353991413985062968128575299406648128485320232370013025996283661235698095170441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH2)) = q11EdgeS004G026082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P00AtanDown ^ 2) 1 4 q11EdgeS004G026082P00AtanH2 q11EdgeS004G026082P00AtanH1 q11EdgeS004G026082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_366252377bb8aec4 : q11EdgeS004G026082P00AtanH0 = N3.frac (994164643765539764054670513942300663731676396590766644364712729963469924311595717584360807074187078157176439450673923862277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanH0_exact : hsum (-q11EdgeS004G026082P00AtanDown ^ 2) 0 6 = q11EdgeS004G026082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge8 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (-5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P00AtanH0 = N3.frac (994164643765539764054670513942300663731676396590766644364712729963469924311595717584360807074187078157176439450673923862277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_366252377bb8aec4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P00AtanH1 = N3.frac (822352687152983295949353991413985062968128575299406648128485320232370013025996283661235698095170441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_325e6e7b74cbd47d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5688427645714805289 : Int) * (822352687152983295949353991413985062968128575299406648128485320232370013025996283661235698095170441 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1559297920042962858367278858907885260333648484408075091122304679410164888142348052653938665986945646281758833861087483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH1) = N3.frac (-1559297920042962858367278858907885260333648484408075091122304679410164888142348052653938665986945646281758833861087483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1559297920042962858367278858907885260333648484408075091122304679410164888142348052653938665986945646281758833861087483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994164643765539764054670513942300663731676396590766644364712729963469924311595717584360807074187078157176439450673923862277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH1)) = N3.frac (994164643765539764054670513942300663731676396590766644364712729963469924311595717584360807074187078157176439450673923862277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994164643765539764054670513942300663731676396590766644364712729963469924311595717584360807074187078157176439450673923862277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994164643765539764054670513942300663731676396590766644364712729963469924311595717584360807074187078157176439450673923862277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P00AtanDown ^ 2)) * q11EdgeS004G026082P00AtanH1)) = q11EdgeS004G026082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P00AtanDown ^ 2) 0 5 q11EdgeS004G026082P00AtanH1 q11EdgeS004G026082P00AtanH0 q11EdgeS004G026082P00AtanH1_exact hBridge33
theorem q11EdgeS004G026082P00AtanP0_exact : (q11EdgeS004G026082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_725bfda57310c55e : q11EdgeS004G026082P00AtanP1 = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanP1_exact : (q11EdgeS004G026082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G026082P00AtanP1 = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_725bfda57310c55e
  have hBridge2 : q11EdgeS004G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge10 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5688427645714805289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P00AtanP0 * (q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5688427645714805289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5688427645714805289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P00AtanP0 * (q11EdgeS004G026082P00AtanDown ^ 2)) = q11EdgeS004G026082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00AtanDown ^ 2) 0 q11EdgeS004G026082P00AtanP0 q11EdgeS004G026082P00AtanP1 q11EdgeS004G026082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0726625297b819e2 : q11EdgeS004G026082P00AtanP2 = N3.frac (32358209080532482358990575411182373521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanP2_exact : (q11EdgeS004G026082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G026082P00AtanP2 = N3.frac (32358209080532482358990575411182373521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0726625297b819e2
  have hBridge2 : q11EdgeS004G026082P00AtanP1 = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_725bfda57310c55e
  have hBridge3 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge10 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5688427645714805289 : Int) * (5688427645714805289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (32358209080532482358990575411182373521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P00AtanP1 * (q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (32358209080532482358990575411182373521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32358209080532482358990575411182373521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (32358209080532482358990575411182373521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P00AtanP1 * (q11EdgeS004G026082P00AtanDown ^ 2)) = q11EdgeS004G026082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00AtanDown ^ 2) 1 q11EdgeS004G026082P00AtanP1 q11EdgeS004G026082P00AtanP2 q11EdgeS004G026082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99ef8f1c362909a3 : q11EdgeS004G026082P00AtanP3 = N3.frac (184067331099520822964689248789932715678638898381384352569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanP3_exact : (q11EdgeS004G026082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G026082P00AtanP3 = N3.frac (184067331099520822964689248789932715678638898381384352569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99ef8f1c362909a3
  have hBridge2 : q11EdgeS004G026082P00AtanP2 = N3.frac (32358209080532482358990575411182373521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0726625297b819e2
  have hBridge3 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge10 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32358209080532482358990575411182373521 : Int) * (5688427645714805289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (184067331099520822964689248789932715678638898381384352569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P00AtanP2 * (q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (184067331099520822964689248789932715678638898381384352569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184067331099520822964689248789932715678638898381384352569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (184067331099520822964689248789932715678638898381384352569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P00AtanP2 * (q11EdgeS004G026082P00AtanDown ^ 2)) = q11EdgeS004G026082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00AtanDown ^ 2) 2 q11EdgeS004G026082P00AtanP2 q11EdgeS004G026082P00AtanP3 q11EdgeS004G026082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_84fa4286c236c752 : q11EdgeS004G026082P00AtanP4 = N3.frac (1047053694899454797407540851271728592832775200646236813408073444363161937441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanP4_exact : (q11EdgeS004G026082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G026082P00AtanP4 = N3.frac (1047053694899454797407540851271728592832775200646236813408073444363161937441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84fa4286c236c752
  have hBridge2 : q11EdgeS004G026082P00AtanP3 = N3.frac (184067331099520822964689248789932715678638898381384352569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99ef8f1c362909a3
  have hBridge3 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge10 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184067331099520822964689248789932715678638898381384352569 : Int) * (5688427645714805289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1047053694899454797407540851271728592832775200646236813408073444363161937441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P00AtanP3 * (q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (1047053694899454797407540851271728592832775200646236813408073444363161937441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1047053694899454797407540851271728592832775200646236813408073444363161937441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1047053694899454797407540851271728592832775200646236813408073444363161937441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P00AtanP3 * (q11EdgeS004G026082P00AtanDown ^ 2)) = q11EdgeS004G026082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00AtanDown ^ 2) 3 q11EdgeS004G026082P00AtanP3 q11EdgeS004G026082P00AtanP4 q11EdgeS004G026082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7773636b58ab83da : q11EdgeS004G026082P00AtanP5 = N3.frac (5956089184613893683982052322244268023379501287755870560577157939276376797882380346091313925449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanP5_exact : (q11EdgeS004G026082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G026082P00AtanP5 = N3.frac (5956089184613893683982052322244268023379501287755870560577157939276376797882380346091313925449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7773636b58ab83da
  have hBridge2 : q11EdgeS004G026082P00AtanP4 = N3.frac (1047053694899454797407540851271728592832775200646236813408073444363161937441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84fa4286c236c752
  have hBridge3 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge10 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1047053694899454797407540851271728592832775200646236813408073444363161937441 : Int) * (5688427645714805289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5956089184613893683982052322244268023379501287755870560577157939276376797882380346091313925449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P00AtanP4 * (q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (5956089184613893683982052322244268023379501287755870560577157939276376797882380346091313925449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5956089184613893683982052322244268023379501287755870560577157939276376797882380346091313925449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5956089184613893683982052322244268023379501287755870560577157939276376797882380346091313925449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P00AtanP4 * (q11EdgeS004G026082P00AtanDown ^ 2)) = q11EdgeS004G026082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00AtanDown ^ 2) 4 q11EdgeS004G026082P00AtanP4 q11EdgeS004G026082P00AtanP5 q11EdgeS004G026082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41c11b30dd7354fd : q11EdgeS004G026082P00AtanP6 = N3.frac (33880782378100625533972108741884808247996396584628837282498959594810920460093804786993707299193282308475296899761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanP6_exact : (q11EdgeS004G026082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G026082P00AtanP6 = N3.frac (33880782378100625533972108741884808247996396584628837282498959594810920460093804786993707299193282308475296899761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41c11b30dd7354fd
  have hBridge2 : q11EdgeS004G026082P00AtanP5 = N3.frac (5956089184613893683982052322244268023379501287755870560577157939276376797882380346091313925449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7773636b58ab83da
  have hBridge3 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2385042483 : Int) * (-2385042483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5688427645714805289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P00AtanDown ^ 2) = (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanDown) := pow_two q11EdgeS004G026082P00AtanDown
  have hBridge10 : (q11EdgeS004G026082P00AtanDown ^ 2) = N3.frac (5688427645714805289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5956089184613893683982052322244268023379501287755870560577157939276376797882380346091313925449 : Int) * (5688427645714805289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33880782378100625533972108741884808247996396584628837282498959594810920460093804786993707299193282308475296899761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P00AtanP5 * (q11EdgeS004G026082P00AtanDown ^ 2)) = N3.frac (33880782378100625533972108741884808247996396584628837282498959594810920460093804786993707299193282308475296899761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33880782378100625533972108741884808247996396584628837282498959594810920460093804786993707299193282308475296899761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33880782378100625533972108741884808247996396584628837282498959594810920460093804786993707299193282308475296899761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P00AtanP5 * (q11EdgeS004G026082P00AtanDown ^ 2)) = q11EdgeS004G026082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P00AtanDown ^ 2) 5 q11EdgeS004G026082P00AtanP5 q11EdgeS004G026082P00AtanP6 q11EdgeS004G026082P00AtanP5_exact hBridge19
def q11EdgeS004G026082P00AtanSeries : QI := ⟨((-37264683635497797701395389465465982530106999768005455412261244762364904228519029420948434567788099026025807630666645858455837324369500400415768358043999578563 : Rat) / (5005 * 2 ^ 520)), ((-37264683619873446207063848347401026173521099040957946211732967554283967534835820221126594285281868548319060078636163859849720249536934159202502774589306394173 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G026082P00AtanShifted : QI := ⟨((756054877033491233188961831131377703596342545370020636626887005899922924171139945582276426042839136485054558493320233423483240312905407033035849833680603001874069223365181357 : Rat) / (477313995361328125 * 2 ^ 520)), ((151210975406996257492732984689077317741979845352476049164647898293149287411450676914124384293402095194581396871942583901311119518996062239440482256134771419877281314952701559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G026082P00AtanPositive : QI := ⟨((363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G026082P00AtanValue : QI := ⟨((1219707927633 : Rat) / 1099511627776), ((1219707927635 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_713cfd474d5a340b : q11EdgeS004G026082P00AtanSeries.lo = N3.frac (-37264683635497797701395389465465982530106999768005455412261244762364904228519029420948434567788099026025807630666645858455837324369500400415768358043999578563) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a7c6298951262d2 : q11EdgeS004G026082P00AtanSeries.hi = N3.frac (-37264683619873446207063848347401026173521099040957946211732967554283967534835820221126594285281868548319060078636163859849720249536934159202502774589306394173) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanSeries_exact : atser q11EdgeS004G026082P00AtanRatio = q11EdgeS004G026082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082P00AtanRatio q11EdgeS004G026082P00AtanDown q11EdgeS004G026082P00AtanUp q11EdgeS004G026082P00AtanH0 q11EdgeS004G026082P00AtanP6 q11EdgeS004G026082P00AtanSeries
    q11EdgeS004G026082P00AtanDown_exact q11EdgeS004G026082P00AtanUp_exact q11EdgeS004G026082P00AtanH0_exact q11EdgeS004G026082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P00AtanDown = N3.frac (-2385042483) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P00AtanUp = N3.frac (-1192521241) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P00AtanH0 = N3.frac (994164643765539764054670513942300663731676396590766644364712729963469924311595717584360807074187078157176439450673923862277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_366252377bb8aec4
  have hBridge7 : q11EdgeS004G026082P00AtanP6 = N3.frac (33880782378100625533972108741884808247996396584628837282498959594810920460093804786993707299193282308475296899761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41c11b30dd7354fd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-2385042483 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385042482 rfl
  have hBridge11 : q11EdgeS004G026082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-2385042483 : Int) * (994164643765539764054670513942300663731676396590766644364712729963469924311595717584360807074187078157176439450673923862277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-2371124910477373428696185510319830893759145518677334812349192407053782807575950315959570661272103114094507159416534491391838086113791 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanH0) = N3.frac (-2371124910477373428696185510319830893759145518677334812349192407053782807575950315959570661272103114094507159416534491391838086113791) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G026082P00AtanDown) = N3.frac (2385042483) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2385042483) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2385042483 : Int) * (33880782378100625533972108741884808247996396584628837282498959594810920460093804786993707299193282308475296899761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (80807105329047760747398039086490949163780205485255881705654291036924511649657630582088757762243169933925894061968177546563 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G026082P00AtanDown) * q11EdgeS004G026082P00AtanP6) = N3.frac (80807105329047760747398039086490949163780205485255881705654291036924511649657630582088757762243169933925894061968177546563) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80807105329047760747398039086490949163780205485255881705654291036924511649657630582088757762243169933925894061968177546563 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (80807105329047760747398039086490949163780205485255881705654291036924511649657630582088757762243169933925894061968177546563 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G026082P00AtanDown) * q11EdgeS004G026082P00AtanP6) / (13 : Rat)) = N3.frac (80807105329047760747398039086490949163780205485255881705654291036924511649657630582088757762243169933925894061968177546563) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-2371124910477373428696185510319830893759145518677334812349192407053782807575950315959570661272103114094507159416534491391838086113791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (80807105329047760747398039086490949163780205485255881705654291036924511649657630582088757762243169933925894061968177546563 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-37264683635497797701395389465465982530106999768005455412261244762364904228519029420948434567788099026025807630666645858455837324369500400415768358043999578563 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanH0) - (((-q11EdgeS004G026082P00AtanDown) * q11EdgeS004G026082P00AtanP6) / (13 : Rat))) = N3.frac (-37264683635497797701395389465465982530106999768005455412261244762364904228519029420948434567788099026025807630666645858455837324369500400415768358043999578563) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-2371124910477373428696185510319830893759145518677334812349192407053782807575950315959570661272103114094507159416534491391838086113791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (80807105329047760747398039086490949163780205485255881705654291036924511649657630582088757762243169933925894061968177546563 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-37264683635497797701395389465465920308635896401229679915771148164334048117760805773919521213984000594151837394291097650112360397128651277477340642547288725053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanH0) + (((-q11EdgeS004G026082P00AtanDown) * q11EdgeS004G026082P00AtanP6) / (13 : Rat))) = N3.frac (-37264683635497797701395389465465920308635896401229679915771148164334048117760805773919521213984000594151837394291097650112360397128651277477340642547288725053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1192521241 : Int) * 1099511627776 - (-2385042483 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G026082P00AtanUp - q11EdgeS004G026082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-37264683635497797701395389465465920308635896401229679915771148164334048117760805773919521213984000594151837394291097650112360397128651277477340642547288725053 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-37264683619873446207063848347401026173521099040957946211732967554283967534835820221126594285281868548319060078636163859849720249536934159202502774589306394173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanH0) + (((-q11EdgeS004G026082P00AtanDown) * q11EdgeS004G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P00AtanUp - q11EdgeS004G026082P00AtanDown)) = N3.frac (-37264683619873446207063848347401026173521099040957946211732967554283967534835820221126594285281868548319060078636163859849720249536934159202502774589306394173) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G026082P00AtanSeries.lo = N3.frac (-37264683635497797701395389465465982530106999768005455412261244762364904228519029420948434567788099026025807630666645858455837324369500400415768358043999578563) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_713cfd474d5a340b
  have hBridge53 : q11EdgeS004G026082P00AtanSeries.hi = N3.frac (-37264683619873446207063848347401026173521099040957946211732967554283967534835820221126594285281868548319060078636163859849720249536934159202502774589306394173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a7c6298951262d2
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-37264683635497797701395389465465982530106999768005455412261244762364904228519029420948434567788099026025807630666645858455837324369500400415768358043999578563 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-37264683635497797701395389465465982530106999768005455412261244762364904228519029420948434567788099026025807630666645858455837324369500400415768358043999578563 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanH0) - (((-q11EdgeS004G026082P00AtanDown) * q11EdgeS004G026082P00AtanP6) / (13 : Rat))) = q11EdgeS004G026082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-37264683619873446207063848347401026173521099040957946211732967554283967534835820221126594285281868548319060078636163859849720249536934159202502774589306394173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-37264683619873446207063848347401026173521099040957946211732967554283967534835820221126594285281868548319060078636163859849720249536934159202502774589306394173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G026082P00AtanDown * q11EdgeS004G026082P00AtanH0) + (((-q11EdgeS004G026082P00AtanDown) * q11EdgeS004G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P00AtanUp - q11EdgeS004G026082P00AtanDown)) = q11EdgeS004G026082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7e8716d00baad642 : q11EdgeS004G026082P00AtanShifted.lo = N3.frac (756054877033491233188961831131377703596342545370020636626887005899922924171139945582276426042839136485054558493320233423483240312905407033035849833680603001874069223365181357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7116267c7dcb9aa4 : q11EdgeS004G026082P00AtanShifted.hi = N3.frac (151210975406996257492732984689077317741979845352476049164647898293149287411450676914124384293402095194581396871942583901311119518996062239440482256134771419877281314952701559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanShifted_exact : atanS q11EdgeS004G026082P00AtanReduced = q11EdgeS004G026082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082P00AtanReduced q11EdgeS004G026082P00AtanRatio q11EdgeS004G026082P00AtanIndex q11EdgeS004G026082P00AtanSeries q11EdgeS004G026082P00AtanShifted
    q11EdgeS004G026082P00AtanIndex_exact q11EdgeS004G026082P00AtanRatio_exact q11EdgeS004G026082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082P00AtanSeries.lo = N3.frac (-37264683635497797701395389465465982530106999768005455412261244762364904228519029420948434567788099026025807630666645858455837324369500400415768358043999578563) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_713cfd474d5a340b
  have hBridge9 : q11EdgeS004G026082P00AtanSeries.hi = N3.frac (-37264683619873446207063848347401026173521099040957946211732967554283967534835820221126594285281868548319060078636163859849720249536934159202502774589306394173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a7c6298951262d2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-37264683635497797701395389465465982530106999768005455412261244762364904228519029420948434567788099026025807630666645858455837324369500400415768358043999578563 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (756054877033491233188961831131377703596342545370020636626887005899922924171139945582276426042839136485054558493320233423483240312905407033035849833680603001874069223365181357 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G026082P00AtanSeries.lo) = N3.frac (756054877033491233188961831131377703596342545370020636626887005899922924171139945582276426042839136485054558493320233423483240312905407033035849833680603001874069223365181357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-37264683619873446207063848347401026173521099040957946211732967554283967534835820221126594285281868548319060078636163859849720249536934159202502774589306394173 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (151210975406996257492732984689077317741979845352476049164647898293149287411450676914124384293402095194581396871942583901311119518996062239440482256134771419877281314952701559 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G026082P00AtanSeries.hi) = N3.frac (151210975406996257492732984689077317741979845352476049164647898293149287411450676914124384293402095194581396871942583901311119518996062239440482256134771419877281314952701559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082P00AtanShifted.lo = N3.frac (756054877033491233188961831131377703596342545370020636626887005899922924171139945582276426042839136485054558493320233423483240312905407033035849833680603001874069223365181357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e8716d00baad642
  have hBridge21 : q11EdgeS004G026082P00AtanShifted.hi = N3.frac (151210975406996257492732984689077317741979845352476049164647898293149287411450676914124384293402095194581396871942583901311119518996062239440482256134771419877281314952701559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7116267c7dcb9aa4
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (756054877033491233188961831131377703596342545370020636626887005899922924171139945582276426042839136485054558493320233423483240312905407033035849833680603001874069223365181357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (756054877033491233188961831131377703596342545370020636626887005899922924171139945582276426042839136485054558493320233423483240312905407033035849833680603001874069223365181357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G026082P00AtanSeries.lo) = q11EdgeS004G026082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (151210975406996257492732984689077317741979845352476049164647898293149287411450676914124384293402095194581396871942583901311119518996062239440482256134771419877281314952701559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (151210975406996257492732984689077317741979845352476049164647898293149287411450676914124384293402095194581396871942583901311119518996062239440482256134771419877281314952701559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G026082P00AtanSeries.hi) = q11EdgeS004G026082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_de18c2b3d5de111f : q11EdgeS004G026082P00AtanPositive.lo = N3.frac (363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ffa6239b54e016e : q11EdgeS004G026082P00AtanPositive.hi = N3.frac (1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P00AtanPositive_exact : atanP q11EdgeS004G026082P00AtanMagnitude = q11EdgeS004G026082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082P00AtanMagnitude q11EdgeS004G026082P00AtanReduced q11EdgeS004G026082P00AtanShifted q11EdgeS004G026082P00AtanPositive
    q11EdgeS004G026082P00AtanReduced_exact q11EdgeS004G026082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P00AtanMagnitude = N3.frac (10375659998139245033031) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (10375659998139245033031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5215932906989245033030 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082P00AtanShifted.lo = N3.frac (756054877033491233188961831131377703596342545370020636626887005899922924171139945582276426042839136485054558493320233423483240312905407033035849833680603001874069223365181357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e8716d00baad642
  have hBridge24 : q11EdgeS004G026082P00AtanShifted.hi = N3.frac (151210975406996257492732984689077317741979845352476049164647898293149287411450676914124384293402095194581396871942583901311119518996062239440482256134771419877281314952701559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7116267c7dcb9aa4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (151210975406996257492732984689077317741979845352476049164647898293149287411450676914124384293402095194581396871942583901311119518996062239440482256134771419877281314952701559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P00AtanShifted.hi) = N3.frac (363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (756054877033491233188961831131377703596342545370020636626887005899922924171139945582276426042839136485054558493320233423483240312905407033035849833680603001874069223365181357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P00AtanShifted.lo) = N3.frac (1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082P00AtanPositive.lo = N3.frac (363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de18c2b3d5de111f
  have hBridge46 : q11EdgeS004G026082P00AtanPositive.hi = N3.frac (1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ffa6239b54e016e
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P00AtanShifted.hi) = q11EdgeS004G026082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P00AtanShifted.lo) = q11EdgeS004G026082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082P00AtanValue_exact : atanI q11EdgeS004G026082P00AtanArgument = q11EdgeS004G026082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082P00AtanArgument q11EdgeS004G026082P00AtanMagnitude q11EdgeS004G026082P00AtanPositive q11EdgeS004G026082P00AtanValue
    q11EdgeS004G026082P00AtanMagnitude_exact q11EdgeS004G026082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P00AtanArgument = N3.frac (10375659998139245033031) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (10375659998139245033031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10375659998139245033031 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P00AtanPositive.lo = N3.frac (363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de18c2b3d5de111f
  have hBridge10 : q11EdgeS004G026082P00AtanPositive.hi = N3.frac (1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ffa6239b54e016e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1219707927633 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25154059536113470472390507572264492259926989412766302623569788499499599844657246551972162930874163647757738466856226593123896081423717768484714877860207323786796942925758464 rfl
  have hInt13 : (363486201892125896506666318152375981300896439401566763232858375632908871570431582032733525655484290394011421483565262641138418602331317658495157121167782894422383567983876489 : Int) * 1099511627776 < ((1219707927633 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302512340314290330715929781080178182876958879396144482803707677446923393175450676391843173310948842483046018614312536514898751298819410076153470733836330276213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G026082P00AtanPositive.lo) = N3.frac (1219707927633) 1099511627776 := root129_rdn_cert (1219707927633 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1219707927635 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125770308488757852372534052319488540556465321513151823164053759578194698756663821452891906038902183992548771362448094917440139844542605234610987955185269489444454360204443647 rfl
  have hInt17 : (1817431009462119536816226343072148886647746885616504492239066510450590640373953285800673698527095489531504916690264574442034544220760711534342913237338246765740209831610122323 : Int) * 1099511627776 ≤ (1219707927635 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1512561690763261153569067390942724835127964022531402103972333570153920266343875793266184775170212846661470014043395720622673097056673033988579940103297418510555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G026082P00AtanPositive.hi) = N3.frac (1219707927635) 1099511627776 := root129_rup_cert (1219707927635 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082P00AtanValue.lo = N3.frac (1219707927633) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G026082P00AtanValue.hi = N3.frac (1219707927635) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1219707927633 : Int) * 1099511627776 = (1219707927633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082P00AtanPositive.lo) = q11EdgeS004G026082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1219707927635 : Int) * 1099511627776 = (1219707927635 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082P00AtanPositive.hi) = q11EdgeS004G026082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082P00 : EV := ⟨⟨((393134938573 : Rat) / 1099511627776), ((196567469289 : Rat) / 549755813888)⟩, ⟨((720883299609 : Rat) / 1099511627776), ((360441649805 : Rat) / 549755813888)⟩, ⟨((1219707927633 : Rat) / 1099511627776), ((1219707927635 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G026082P00AtU_exact : edge q11EdgeS004G026082P00U q11EdgeS004G026082Y = q11EdgeS004G026082P00 := by
  refine q11Edge082_exact q11EdgeS004G026082P00U q11EdgeS004G026082Y q11EdgeS004G026082P00LogArgument q11EdgeS004G026082P00AtanArgument q11EdgeS004G026082P00LogValue q11EdgeS004G026082P00AtanValue q11EdgeS004G026082P00
    q11EdgeS004G026082P00LogArgument_exact q11EdgeS004G026082P00AtanArgument_exact q11EdgeS004G026082P00LogValue_exact q11EdgeS004G026082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P00U = N3.frac (10375659998139245033031) (6015342333485144845000) := rfl
  have hBridge5 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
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
  have hInt17 : 0 < (6015342333485144845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6015342333485144844999 rfl
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (10375659998139245033031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10375659998139245033031 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082P00LogValue.lo = N3.frac (720883299609) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G026082P00LogValue.hi = N3.frac (360441649805) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (720883299609 : Int) * (1099511627776 : Int) = (720883299609 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.lo) = N3.frac (720883299609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (360441649805 : Int) * (549755813888 : Int) = (360441649805 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.hi) = N3.frac (360441649805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082P00AtanValue.lo = N3.frac (1219707927633) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G026082P00AtanValue.hi = N3.frac (1219707927635) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((720883299609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-378628328167 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.lo) - (1 : Rat)) = N3.frac (-378628328167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10375659998139245033031 : Int) * (-378628328167 : Int) * (6613938840720133839641085214720000 : Int) = (-3928518798724680677728086222684177 : Int) * 6015342333485144845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.lo) - (1 : Rat))) = N3.frac (-3928518798724680677728086222684177) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (1219707927633 : Int) * (10334279438625209124439195648 : Int) = (9833375058591271554293671875 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082P00AtanValue.lo) = N3.frac (9833375058591271554293671875) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3928518798724680677728086222684177 : Int) * 10334279438625209124439195648 + (9833375058591271554293671875 : Int) * 6613938840720133839641085214720000) * (6613938840720133839641085214720000 : Int) = (2364841238773733117019863777315823 : Int) * 6613938840720133839641085214720000 * 10334279438625209124439195648 := rfl
  have hBridge57 : ((q11EdgeS004G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P00AtanValue.lo)) = N3.frac (2364841238773733117019863777315823) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((360441649805 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-189314164083 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.hi) - (1 : Rat)) = N3.frac (-189314164083) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10375659998139245033031 : Int) * (-189314164083 : Int) * (3306969420360066919820542607360000 : Int) = (-1964259399357152508864973488825573 : Int) * 6015342333485144845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1964259399357152508864973488825573) (3306969420360066919820542607360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (1219707927635 : Int) * (10334279438625209124439195648 : Int) = (9833375058607395701453515625 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082P00AtanValue.hi) = N3.frac (9833375058607395701453515625) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3306969420360066919820542607360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1964259399357152508864973488825573 : Int) * 10334279438625209124439195648 + (9833375058607395701453515625 : Int) * 3306969420360066919820542607360000) * (3306969420360066919820542607360000 : Int) = (1182420619397214115600151511174427 : Int) * 3306969420360066919820542607360000 * 10334279438625209124439195648 := rfl
  have hBridge77 : ((q11EdgeS004G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P00AtanValue.hi)) = N3.frac (1182420619397214115600151511174427) (3306969420360066919820542607360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6613938840720133839641085214720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (393134938573 : Int) * 6613938840720133839641085214720000 ≤ (2364841238773733117019863777315823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3830937515072043666294815376539648 rfl
  have hInt80 : (2364841238773733117019863777315823 : Int) * 1099511627776 < ((393134938573 : Int)+1) * 6613938840720133839641085214720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2783001325648090173346269838180351 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P00AtanValue.lo))) = N3.frac (393134938573) 1099511627776 := root129_rdn_cert (393134938573 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3306969420360066919820542607360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((393134938578 : Int)-1) * 3306969420360066919820542607360000 < (1182420619397214115600151511174427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64850415868221396335456107364351 rfl
  have hInt84 : (1182420619397214115600151511174427 : Int) * 1099511627776 ≤ (393134938578 : Int) * 3306969420360066919820542607360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3242119004491845523485086499995648 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P00AtanValue.hi))) = N3.frac (393134938578) 1099511627776 := root129_rup_cert (393134938578 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082P00.g.lo = N3.frac (393134938573) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (393134938573 : Int) * 1099511627776 = (393134938573 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P00AtanValue.lo))) = q11EdgeS004G026082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082P00.g.hi = N3.frac (196567469289) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (393134938578 : Int) * 549755813888 = (196567469289 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P00AtanValue.hi))) = q11EdgeS004G026082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082P00.l.lo = N3.frac (720883299609) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (720883299609 : Int) * 1099511627776 = (720883299609 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.lo) = q11EdgeS004G026082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082P00.l.hi = N3.frac (360441649805) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (360441649805 : Int) * 549755813888 = (360441649805 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P00LogValue.hi) = q11EdgeS004G026082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082P00.a.lo = N3.frac (1219707927633) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1219707927633 : Int) * 1099511627776 = (1219707927633 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G026082P00AtanValue.lo = q11EdgeS004G026082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082P00.a.hi = N3.frac (1219707927635) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1219707927635 : Int) * 1099511627776 = (1219707927635 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G026082P00AtanValue.hi = q11EdgeS004G026082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082P00_exact : edge (q11EdgeS004G026082X - pinnedEdge 0) q11EdgeS004G026082Y = q11EdgeS004G026082P00 := by
  rw [q11EdgeS004G026082P00U_exact]
  exact q11EdgeS004G026082P00AtU_exact

end Li2Lean.P0.Q11Data
end
