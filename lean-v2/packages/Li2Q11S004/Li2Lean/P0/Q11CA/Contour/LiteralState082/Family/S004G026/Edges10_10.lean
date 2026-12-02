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
def q11EdgeS004G026082F01U : Rat := ((20902509081738248511781 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082F01LogArgument : Rat := ((463537669567297197412941686831668861295791961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082F01AtanArgument : Rat := ((20902509081738248511781 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082F01U_exact : q11EdgeS004G026082X + frequencyEdge 1 = q11EdgeS004G026082F01U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 2 + (3 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (20902509081738248511781 : Int) * 6015342333485144845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G026082X + frequencyEdge 1) = N3.frac (20902509081738248511781) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082F01U = N3.frac (20902509081738248511781) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20902509081738248511781 : Int) * 6015342333485144845000 = (20902509081738248511781 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X + frequencyEdge 1) = q11EdgeS004G026082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082F01LogArgument_exact : q11EdgeS004G026082F01U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082F01LogArgument := by
  have hBridge1 : q11EdgeS004G026082F01U = N3.frac (20902509081738248511781) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20902509081738248511781 : Int) * (20902509081738248511781 : Int) * (36184343389018507536765812290630074025000000 : Int) = (436914885912149957004619186831668861295791961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082F01U * q11EdgeS004G026082F01U) = N3.frac (436914885912149957004619186831668861295791961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01U ^ 2) = (q11EdgeS004G026082F01U * q11EdgeS004G026082F01U) := pow_two q11EdgeS004G026082F01U
  have hBridge8 : (q11EdgeS004G026082F01U ^ 2) = N3.frac (436914885912149957004619186831668861295791961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((436914885912149957004619186831668861295791961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (463537669567297197412941686831668861295791961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082F01U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (463537669567297197412941686831668861295791961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082F01LogArgument = N3.frac (463537669567297197412941686831668861295791961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (463537669567297197412941686831668861295791961 : Int) * 36184343389018507536765812290630074025000000 = (463537669567297197412941686831668861295791961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082F01U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082F01AtanArgument_exact : q11EdgeS004G026082F01U / q11EdgeS004G026082Y = q11EdgeS004G026082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G026082F01U = N3.frac (20902509081738248511781) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20902509081738248511781 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (20902509081738248511781 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082F01U / q11EdgeS004G026082Y) = N3.frac (20902509081738248511781) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082F01AtanArgument = N3.frac (20902509081738248511781) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20902509081738248511781 : Int) * 5159727091150000000000 = (20902509081738248511781 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082F01U / q11EdgeS004G026082Y) = q11EdgeS004G026082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082F01LogK : Int := 4
def q11EdgeS004G026082F01LogDown : Rat := ((55020457601 : Rat) / 68719476736)
def q11EdgeS004G026082F01LogUp : Rat := ((880327321617 : Rat) / 1099511627776)
def q11EdgeS004G026082F01LogY : Rat := ((-13699019135 : Rat) / 123739934337)
theorem q11EdgeS004G026082F01LogK_exact : logRed q11EdgeS004G026082F01LogArgument = q11EdgeS004G026082F01LogK := by
  have hBridge1 : q11EdgeS004G026082F01LogArgument = N3.frac (463537669567297197412941686831668861295791961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9064946400590092560613688107528973172273641 : Int) * 463537669567297197412941686831668861295791961 + (-116126029540091849116550015784434075994002244 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082F01LogArgument.num = (463537669567297197412941686831668861295791961 : Int) ∧ q11EdgeS004G026082F01LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (9064946400590092560613688107528973172273641) (-116126029540091849116550015784434075994002244) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 463537669567297197412941686831668861295791961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (463537669567297197412941686831668861295791961 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 463537669567297197412941686831668861295791961 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (578949494224296120588252996650081184400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (463537669567297197412941686831668861295791961 : Int) * 1 * (578949494224296120588252996650081184400000000 : Int) = (463537669567297197412941686831668861295791961 : Int) * 36184343389018507536765812290630074025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082F01LogArgument / pow2z (4 : Int)) = N3.frac (463537669567297197412941686831668861295791961) (578949494224296120588252996650081184400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (578949494224296120588252996650081184400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578949494224296120588252996650081184399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (463537669567297197412941686831668861295791961 : Int) * 3 ≤ (4 : Int) * 578949494224296120588252996650081184400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 925184968195292890114186926105318153712624117 rfl
  have hBridge42 : (q11EdgeS004G026082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (578949494224296120588252996650081184400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578949494224296120588252996650081184399999999 rfl
  have hInt45 : (2 : Int) * 578949494224296120588252996650081184400000000 ≤ (463537669567297197412941686831668861295791961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232714020253299351062319067194844215087375883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G026082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 463537669567297197412941686831668861295791961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G026082F01LogDown_exact : rdn (q11EdgeS004G026082F01LogArgument / pow2z q11EdgeS004G026082F01LogK) = q11EdgeS004G026082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F01LogArgument = N3.frac (463537669567297197412941686831668861295791961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (578949494224296120588252996650081184400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463537669567297197412941686831668861295791961 : Int) * 1 * (578949494224296120588252996650081184400000000 : Int) = (463537669567297197412941686831668861295791961 : Int) * 36184343389018507536765812290630074025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F01LogArgument / pow2z q11EdgeS004G026082F01LogK) = N3.frac (463537669567297197412941686831668861295791961) (578949494224296120588252996650081184400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (578949494224296120588252996650081184400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (880327321616 : Int) * 578949494224296120588252996650081184400000000 ≤ (463537669567297197412941686831668861295791961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20093713950215243303664358139581667765108736 rfl
  have hInt18 : (463537669567297197412941686831668861295791961 : Int) * 1099511627776 < ((880327321616 : Int)+1) * 578949494224296120588252996650081184400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558855780274080877284588638510499516634891263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082F01LogArgument / pow2z q11EdgeS004G026082F01LogK)) = N3.frac (880327321616) 1099511627776 := root129_rdn_cert (880327321616 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F01LogDown = N3.frac (55020457601) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (880327321616 : Int) * 68719476736 = (55020457601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082F01LogArgument / pow2z q11EdgeS004G026082F01LogK)) = q11EdgeS004G026082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F01LogUp_exact : rup (q11EdgeS004G026082F01LogArgument / pow2z q11EdgeS004G026082F01LogK) = q11EdgeS004G026082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F01LogArgument = N3.frac (463537669567297197412941686831668861295791961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (578949494224296120588252996650081184400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463537669567297197412941686831668861295791961 : Int) * 1 * (578949494224296120588252996650081184400000000 : Int) = (463537669567297197412941686831668861295791961 : Int) * 36184343389018507536765812290630074025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F01LogArgument / pow2z q11EdgeS004G026082F01LogK) = N3.frac (463537669567297197412941686831668861295791961) (578949494224296120588252996650081184400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (578949494224296120588252996650081184400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((880327321617 : Int)-1) * 578949494224296120588252996650081184400000000 < (463537669567297197412941686831668861295791961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20093713950215243303664358139581667765108735 rfl
  have hInt18 : (463537669567297197412941686831668861295791961 : Int) * 1099511627776 ≤ (880327321617 : Int) * 578949494224296120588252996650081184400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 558855780274080877284588638510499516634891264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082F01LogArgument / pow2z q11EdgeS004G026082F01LogK)) = N3.frac (880327321617) 1099511627776 := root129_rup_cert (880327321617 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F01LogUp = N3.frac (880327321617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (880327321617 : Int) * 1099511627776 = (880327321617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082F01LogArgument / pow2z q11EdgeS004G026082F01LogK)) = q11EdgeS004G026082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F01LogY_exact : logCoordinate q11EdgeS004G026082F01LogDown = q11EdgeS004G026082F01LogY := by
  have hBridge1 : q11EdgeS004G026082F01LogDown = N3.frac (55020457601) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((55020457601 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-13699019135 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082F01LogDown - (1 : Rat)) = N3.frac (-13699019135) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((55020457601 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (123739934337 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082F01LogDown + (1 : Rat)) = N3.frac (123739934337) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13699019135 : Int) * 68719476736 * (123739934337 : Int) = (-13699019135 : Int) * 68719476736 * (123739934337 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082F01LogDown - (1 : Rat)) / (q11EdgeS004G026082F01LogDown + (1 : Rat))) = N3.frac (-13699019135) (123739934337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082F01LogDown = ((q11EdgeS004G026082F01LogDown - (1 : Rat)) / (q11EdgeS004G026082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082F01LogDown = N3.frac (-13699019135) (123739934337) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt23 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13699019135 : Int) * 123739934337 = (-13699019135 : Int) * 123739934337 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082F01LogDown = q11EdgeS004G026082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082F01LogH0 : Rat := ((65068877150116603037717400381533176335737192329060198590873481372466708999919611043444957464369174455224440853148 : Rat) / 64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373)
def q11EdgeS004G026082F01LogH1 : Rat := ((1421211001597462502786150989138306365820280049259299236749564671416601516617513169168990799 : Rat) / 4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317)
def q11EdgeS004G026082F01LogH2 : Rat := ((278850728620429781407164685879419008274418734999503166630171967849568 : Rat) / 1382038103274042353400622997990556422343048175909238921156739472398465)
def q11EdgeS004G026082F01LogH3 : Rat := ((2603716592934503099227929020945417606411894071 : Rat) / 18052204724224567187066823132097924076944683597)
def q11EdgeS004G026082F01LogH4 : Rat := ((18901805886036183695476 : Rat) / 168427284846975787925259)
def q11EdgeS004G026082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F01LogP1 : Rat := ((187663125261096148225 : Rat) / 15311571349725071629569)
def q11EdgeS004G026082F01LogP2 : Rat := ((35217448582761863270904604867931170650625 : Rat) / 234444217197721651780088612105167845155125761)
def q11EdgeS004G026082F01LogP3 : Rat := ((6609016464763052567511787358863467811636984184418354688890625 : Rat) / 3589709359153356762079540254520925772319605651712308886121401227009)
def q11EdgeS004G026082F01LogP4 : Rat := ((1240268684679475571863774952770339269553205076908211150782492941964335385812890625 : Rat) / 54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121)
def q11EdgeS004G026082F01LogP5 : Rat := ((232752697530419385511016222460220099211138694805262104999937644123774418959864154528518177740712890625 : Rat) / 841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849)
def q11EdgeS004G026082F01LogP6 : Rat := ((43679098631509117259747997558377800995625523465332427298274175178444627002965662753512564470769907907466771632793212890625 : Rat) / 12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081)
theorem q11EdgeS004G026082F01LogH6_exact : hsum (q11EdgeS004G026082F01LogY ^ 2) 6 0 = q11EdgeS004G026082F01LogH6 := by
  have hBridge1 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt2 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge6 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge8 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082F01LogH5_exact : hsum (q11EdgeS004G026082F01LogY ^ 2) 5 1 = q11EdgeS004G026082F01LogH5 := by
  have hBridge1 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt2 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge6 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge8 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187663125261096148225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15311571349725071629569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH6)) = q11EdgeS004G026082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 5 0 q11EdgeS004G026082F01LogH6 q11EdgeS004G026082F01LogH5 q11EdgeS004G026082F01LogH6_exact hBridge32
theorem q11EdgeS004G026082F01LogH4_exact : hsum (q11EdgeS004G026082F01LogY ^ 2) 4 2 = q11EdgeS004G026082F01LogH4 := by
  have hBridge1 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt2 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge6 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge8 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F01LogH4 = N3.frac (18901805886036183695476) (168427284846975787925259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168427284846975787925259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187663125261096148225 : Int) * (1 : Int) * (168427284846975787925259 : Int) = (187663125261096148225 : Int) * 15311571349725071629569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH5) = N3.frac (187663125261096148225) (168427284846975787925259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168427284846975787925259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168427284846975787925259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168427284846975787925259 + (187663125261096148225 : Int) * 9) * (168427284846975787925259 : Int) = (18901805886036183695476 : Int) * 9 * 168427284846975787925259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH5)) = N3.frac (18901805886036183695476) (168427284846975787925259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168427284846975787925259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168427284846975787925259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18901805886036183695476 : Int) * 168427284846975787925259 = (18901805886036183695476 : Int) * 168427284846975787925259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH5)) = q11EdgeS004G026082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 4 1 q11EdgeS004G026082F01LogH5 q11EdgeS004G026082F01LogH4 q11EdgeS004G026082F01LogH5_exact hBridge32
theorem q11EdgeS004G026082F01LogH3_exact : hsum (q11EdgeS004G026082F01LogY ^ 2) 3 3 = q11EdgeS004G026082F01LogH3 := by
  have hBridge1 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt2 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge6 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge8 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F01LogH3 = N3.frac (2603716592934503099227929020945417606411894071) (18052204724224567187066823132097924076944683597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F01LogH4 = N3.frac (18901805886036183695476) (168427284846975787925259) := rfl
  have hInt19 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168427284846975787925259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2578886389174938169580974733156846296706383371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187663125261096148225 : Int) * (18901805886036183695476 : Int) * (2578886389174938169580974733156846296706383371 : Int) = (3547171965652132806707755398367329957930100 : Int) * 15311571349725071629569 * 168427284846975787925259 := rfl
  have hBridge23 : ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH4) = N3.frac (3547171965652132806707755398367329957930100) (2578886389174938169580974733156846296706383371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2578886389174938169580974733156846296706383371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18052204724224567187066823132097924076944683597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2578886389174938169580974733156846296706383371 + (3547171965652132806707755398367329957930100 : Int) * 7) * (18052204724224567187066823132097924076944683597 : Int) = (2603716592934503099227929020945417606411894071 : Int) * 7 * 2578886389174938169580974733156846296706383371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH4)) = N3.frac (2603716592934503099227929020945417606411894071) (18052204724224567187066823132097924076944683597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18052204724224567187066823132097924076944683597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18052204724224567187066823132097924076944683597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2603716592934503099227929020945417606411894071 : Int) * 18052204724224567187066823132097924076944683597 = (2603716592934503099227929020945417606411894071 : Int) * 18052204724224567187066823132097924076944683597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH4)) = q11EdgeS004G026082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 3 2 q11EdgeS004G026082F01LogH4 q11EdgeS004G026082F01LogH3 q11EdgeS004G026082F01LogH4_exact hBridge32
theorem q11EdgeS004G026082F01LogH2_exact : hsum (q11EdgeS004G026082F01LogY ^ 2) 2 4 = q11EdgeS004G026082F01LogH2 := by
  have hBridge1 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt2 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge6 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge8 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F01LogH2 = N3.frac (278850728620429781407164685879419008274418734999503166630171967849568) (1382038103274042353400622997990556422343048175909238921156739472398465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F01LogH3 = N3.frac (2603716592934503099227929020945417606411894071) (18052204724224567187066823132097924076944683597) := rfl
  have hInt19 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18052204724224567187066823132097924076944683597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276407620654808470680124599598111284468609635181847784231347894479693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187663125261096148225 : Int) * (2603716592934503099227929020945417606411894071 : Int) * (276407620654808470680124599598111284468609635181847784231347894479693 : Int) = (488621593124262145408017256261544761161819963531076479764814673975 : Int) * 15311571349725071629569 * 18052204724224567187066823132097924076944683597 := rfl
  have hBridge23 : ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH3) = N3.frac (488621593124262145408017256261544761161819963531076479764814673975) (276407620654808470680124599598111284468609635181847784231347894479693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (276407620654808470680124599598111284468609635181847784231347894479693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1382038103274042353400622997990556422343048175909238921156739472398465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 276407620654808470680124599598111284468609635181847784231347894479693 + (488621593124262145408017256261544761161819963531076479764814673975 : Int) * 5) * (1382038103274042353400622997990556422343048175909238921156739472398465 : Int) = (278850728620429781407164685879419008274418734999503166630171967849568 : Int) * 5 * 276407620654808470680124599598111284468609635181847784231347894479693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH3)) = N3.frac (278850728620429781407164685879419008274418734999503166630171967849568) (1382038103274042353400622997990556422343048175909238921156739472398465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1382038103274042353400622997990556422343048175909238921156739472398465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1382038103274042353400622997990556422343048175909238921156739472398465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278850728620429781407164685879419008274418734999503166630171967849568 : Int) * 1382038103274042353400622997990556422343048175909238921156739472398465 = (278850728620429781407164685879419008274418734999503166630171967849568 : Int) * 1382038103274042353400622997990556422343048175909238921156739472398465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH3)) = q11EdgeS004G026082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 2 3 q11EdgeS004G026082F01LogH3 q11EdgeS004G026082F01LogH2 q11EdgeS004G026082F01LogH3_exact hBridge32
theorem q11EdgeS004G026082F01LogH1_exact : hsum (q11EdgeS004G026082F01LogY ^ 2) 1 5 = q11EdgeS004G026082F01LogH1 := by
  have hBridge1 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt2 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge6 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge8 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F01LogH1 = N3.frac (1421211001597462502786150989138306365820280049259299236749564671416601516617513169168990799) (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F01LogH2 = N3.frac (278850728620429781407164685879419008274418734999503166630171967849568) (1382038103274042353400622997990556422343048175909238921156739472398465) := rfl
  have hInt19 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1382038103274042353400622997990556422343048175909238921156739472398465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187663125261096148225 : Int) * (278850728620429781407164685879419008274418734999503166630171967849568 : Int) * (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 : Int) = (10465999842848728558892881262252912835707325445970754641272212973975542930978148206043360 : Int) * 15311571349725071629569 * 1382038103274042353400622997990556422343048175909238921156739472398465 := rfl
  have hBridge23 : ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH2) = N3.frac (10465999842848728558892881262252912835707325445970754641272212973975542930978148206043360) (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 + (10465999842848728558892881262252912835707325445970754641272212973975542930978148206043360 : Int) * 3) * (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 : Int) = (1421211001597462502786150989138306365820280049259299236749564671416601516617513169168990799 : Int) * 3 * 4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH2)) = N3.frac (1421211001597462502786150989138306365820280049259299236749564671416601516617513169168990799) (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1421211001597462502786150989138306365820280049259299236749564671416601516617513169168990799 : Int) * 4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 = (1421211001597462502786150989138306365820280049259299236749564671416601516617513169168990799 : Int) * 4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH2)) = q11EdgeS004G026082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 1 4 q11EdgeS004G026082F01LogH2 q11EdgeS004G026082F01LogH1 q11EdgeS004G026082F01LogH2_exact hBridge32
theorem q11EdgeS004G026082F01LogH0_exact : hsum (q11EdgeS004G026082F01LogY ^ 2) 0 6 = q11EdgeS004G026082F01LogH0 := by
  have hBridge1 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt2 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge6 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge8 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F01LogH0 = N3.frac (65068877150116603037717400381533176335737192329060198590873481372466708999919611043444957464369174455224440853148) (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F01LogH1 = N3.frac (1421211001597462502786150989138306365820280049259299236749564671416601516617513169168990799) (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317) := rfl
  have hInt19 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187663125261096148225 : Int) * (1421211001597462502786150989138306365820280049259299236749564671416601516617513169168990799 : Int) * (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 : Int) = (266708898215232523675262082754867983954512546334826943530954443605631322140594361363432485484823196729365181775 : Int) * 15311571349725071629569 * 4232235005263841322681774323628160358953718171439985446324877375327877921059605062888842317 := rfl
  have hBridge23 : ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH1) = N3.frac (266708898215232523675262082754867983954512546334826943530954443605631322140594361363432485484823196729365181775) (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 + (266708898215232523675262082754867983954512546334826943530954443605631322140594361363432485484823196729365181775 : Int) * 1) * (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 : Int) = (65068877150116603037717400381533176335737192329060198590873481372466708999919611043444957464369174455224440853148 : Int) * 1 * 64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH1)) = N3.frac (65068877150116603037717400381533176335737192329060198590873481372466708999919611043444957464369174455224440853148) (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65068877150116603037717400381533176335737192329060198590873481372466708999919611043444957464369174455224440853148 : Int) * 64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 = (65068877150116603037717400381533176335737192329060198590873481372466708999919611043444957464369174455224440853148 : Int) * 64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F01LogY ^ 2) * q11EdgeS004G026082F01LogH1)) = q11EdgeS004G026082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 0 5 q11EdgeS004G026082F01LogH1 q11EdgeS004G026082F01LogH0 q11EdgeS004G026082F01LogH1_exact hBridge32
theorem q11EdgeS004G026082F01LogP0_exact : (q11EdgeS004G026082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F01LogP0 := by
  have hBridge1 : q11EdgeS004G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082F01LogP1_exact : (q11EdgeS004G026082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F01LogP1 := by
  have hBridge1 : q11EdgeS004G026082F01LogP1 = N3.frac (187663125261096148225) (15311571349725071629569) := rfl
  have hBridge2 : q11EdgeS004G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt4 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge8 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge10 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (187663125261096148225 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 1 * 15311571349725071629569 := rfl
  have hBridge15 : (q11EdgeS004G026082F01LogP0 * (q11EdgeS004G026082F01LogY ^ 2)) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187663125261096148225 : Int) * 15311571349725071629569 = (187663125261096148225 : Int) * 15311571349725071629569 := rfl
  have hBridge19 : (q11EdgeS004G026082F01LogP0 * (q11EdgeS004G026082F01LogY ^ 2)) = q11EdgeS004G026082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 0 q11EdgeS004G026082F01LogP0 q11EdgeS004G026082F01LogP1 q11EdgeS004G026082F01LogP0_exact hBridge19
theorem q11EdgeS004G026082F01LogP2_exact : (q11EdgeS004G026082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F01LogP2 := by
  have hBridge1 : q11EdgeS004G026082F01LogP2 = N3.frac (35217448582761863270904604867931170650625) (234444217197721651780088612105167845155125761) := rfl
  have hBridge2 : q11EdgeS004G026082F01LogP1 = N3.frac (187663125261096148225) (15311571349725071629569) := rfl
  have hBridge3 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt4 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge8 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge10 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge9.trans hBridge8
  have hInt11 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (234444217197721651780088612105167845155125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187663125261096148225 : Int) * (187663125261096148225 : Int) * (234444217197721651780088612105167845155125761 : Int) = (35217448582761863270904604867931170650625 : Int) * 15311571349725071629569 * 15311571349725071629569 := rfl
  have hBridge15 : (q11EdgeS004G026082F01LogP1 * (q11EdgeS004G026082F01LogY ^ 2)) = N3.frac (35217448582761863270904604867931170650625) (234444217197721651780088612105167845155125761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (234444217197721651780088612105167845155125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (234444217197721651780088612105167845155125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35217448582761863270904604867931170650625 : Int) * 234444217197721651780088612105167845155125761 = (35217448582761863270904604867931170650625 : Int) * 234444217197721651780088612105167845155125761 := rfl
  have hBridge19 : (q11EdgeS004G026082F01LogP1 * (q11EdgeS004G026082F01LogY ^ 2)) = q11EdgeS004G026082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 1 q11EdgeS004G026082F01LogP1 q11EdgeS004G026082F01LogP2 q11EdgeS004G026082F01LogP1_exact hBridge19
theorem q11EdgeS004G026082F01LogP3_exact : (q11EdgeS004G026082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F01LogP3 := by
  have hBridge1 : q11EdgeS004G026082F01LogP3 = N3.frac (6609016464763052567511787358863467811636984184418354688890625) (3589709359153356762079540254520925772319605651712308886121401227009) := rfl
  have hBridge2 : q11EdgeS004G026082F01LogP2 = N3.frac (35217448582761863270904604867931170650625) (234444217197721651780088612105167845155125761) := rfl
  have hBridge3 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt4 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge8 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge10 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge9.trans hBridge8
  have hInt11 : (234444217197721651780088612105167845155125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3589709359153356762079540254520925772319605651712308886121401227009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35217448582761863270904604867931170650625 : Int) * (187663125261096148225 : Int) * (3589709359153356762079540254520925772319605651712308886121401227009 : Int) = (6609016464763052567511787358863467811636984184418354688890625 : Int) * 234444217197721651780088612105167845155125761 * 15311571349725071629569 := rfl
  have hBridge15 : (q11EdgeS004G026082F01LogP2 * (q11EdgeS004G026082F01LogY ^ 2)) = N3.frac (6609016464763052567511787358863467811636984184418354688890625) (3589709359153356762079540254520925772319605651712308886121401227009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3589709359153356762079540254520925772319605651712308886121401227009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3589709359153356762079540254520925772319605651712308886121401227009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6609016464763052567511787358863467811636984184418354688890625 : Int) * 3589709359153356762079540254520925772319605651712308886121401227009 = (6609016464763052567511787358863467811636984184418354688890625 : Int) * 3589709359153356762079540254520925772319605651712308886121401227009 := rfl
  have hBridge19 : (q11EdgeS004G026082F01LogP2 * (q11EdgeS004G026082F01LogY ^ 2)) = q11EdgeS004G026082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 2 q11EdgeS004G026082F01LogP2 q11EdgeS004G026082F01LogP3 q11EdgeS004G026082F01LogP2_exact hBridge19
theorem q11EdgeS004G026082F01LogP4_exact : (q11EdgeS004G026082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F01LogP4 := by
  have hBridge1 : q11EdgeS004G026082F01LogP4 = N3.frac (1240268684679475571863774952770339269553205076908211150782492941964335385812890625) (54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121) := rfl
  have hBridge2 : q11EdgeS004G026082F01LogP3 = N3.frac (6609016464763052567511787358863467811636984184418354688890625) (3589709359153356762079540254520925772319605651712308886121401227009) := rfl
  have hBridge3 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt4 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge8 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge10 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge9.trans hBridge8
  have hInt11 : (3589709359153356762079540254520925772319605651712308886121401227009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6609016464763052567511787358863467811636984184418354688890625 : Int) * (187663125261096148225 : Int) * (54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121 : Int) = (1240268684679475571863774952770339269553205076908211150782492941964335385812890625 : Int) * 3589709359153356762079540254520925772319605651712308886121401227009 * 15311571349725071629569 := rfl
  have hBridge15 : (q11EdgeS004G026082F01LogP3 * (q11EdgeS004G026082F01LogY ^ 2)) = N3.frac (1240268684679475571863774952770339269553205076908211150782492941964335385812890625) (54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1240268684679475571863774952770339269553205076908211150782492941964335385812890625 : Int) * 54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121 = (1240268684679475571863774952770339269553205076908211150782492941964335385812890625 : Int) * 54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121 := rfl
  have hBridge19 : (q11EdgeS004G026082F01LogP3 * (q11EdgeS004G026082F01LogY ^ 2)) = q11EdgeS004G026082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 3 q11EdgeS004G026082F01LogP3 q11EdgeS004G026082F01LogP4 q11EdgeS004G026082F01LogP3_exact hBridge19
theorem q11EdgeS004G026082F01LogP5_exact : (q11EdgeS004G026082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F01LogP5 := by
  have hBridge1 : q11EdgeS004G026082F01LogP5 = N3.frac (232752697530419385511016222460220099211138694805262104999937644123774418959864154528518177740712890625) (841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849) := rfl
  have hBridge2 : q11EdgeS004G026082F01LogP4 = N3.frac (1240268684679475571863774952770339269553205076908211150782492941964335385812890625) (54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121) := rfl
  have hBridge3 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt4 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge8 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge10 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge9.trans hBridge8
  have hInt11 : (54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1240268684679475571863774952770339269553205076908211150782492941964335385812890625 : Int) * (187663125261096148225 : Int) * (841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849 : Int) = (232752697530419385511016222460220099211138694805262104999937644123774418959864154528518177740712890625 : Int) * 54964090977452484710152913293872212453944391836882927874349056822439973000774091725829121 * 15311571349725071629569 := rfl
  have hBridge15 : (q11EdgeS004G026082F01LogP4 * (q11EdgeS004G026082F01LogY ^ 2)) = N3.frac (232752697530419385511016222460220099211138694805262104999937644123774418959864154528518177740712890625) (841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232752697530419385511016222460220099211138694805262104999937644123774418959864154528518177740712890625 : Int) * 841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849 = (232752697530419385511016222460220099211138694805262104999937644123774418959864154528518177740712890625 : Int) * 841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849 := rfl
  have hBridge19 : (q11EdgeS004G026082F01LogP4 * (q11EdgeS004G026082F01LogY ^ 2)) = q11EdgeS004G026082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 4 q11EdgeS004G026082F01LogP4 q11EdgeS004G026082F01LogP5 q11EdgeS004G026082F01LogP4_exact hBridge19
theorem q11EdgeS004G026082F01LogP6_exact : (q11EdgeS004G026082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F01LogP6 := by
  have hBridge1 : q11EdgeS004G026082F01LogP6 = N3.frac (43679098631509117259747997558377800995625523465332427298274175178444627002965662753512564470769907907466771632793212890625) (12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081) := rfl
  have hBridge2 : q11EdgeS004G026082F01LogP5 = N3.frac (232752697530419385511016222460220099211138694805262104999937644123774418959864154528518177740712890625) (841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849) := rfl
  have hBridge3 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hInt4 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge8 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge10 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge9.trans hBridge8
  have hInt11 : (841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232752697530419385511016222460220099211138694805262104999937644123774418959864154528518177740712890625 : Int) * (187663125261096148225 : Int) * (12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081 : Int) = (43679098631509117259747997558377800995625523465332427298274175178444627002965662753512564470769907907466771632793212890625 : Int) * 841586600674043772909638159724393614958216620554874956458993856218975034776350866001058765959537029331104878849 * 15311571349725071629569 := rfl
  have hBridge15 : (q11EdgeS004G026082F01LogP5 * (q11EdgeS004G026082F01LogY ^ 2)) = N3.frac (43679098631509117259747997558377800995625523465332427298274175178444627002965662753512564470769907907466771632793212890625) (12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43679098631509117259747997558377800995625523465332427298274175178444627002965662753512564470769907907466771632793212890625 : Int) * 12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081 = (43679098631509117259747997558377800995625523465332427298274175178444627002965662753512564470769907907466771632793212890625 : Int) * 12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081 := rfl
  have hBridge19 : (q11EdgeS004G026082F01LogP5 * (q11EdgeS004G026082F01LogY ^ 2)) = q11EdgeS004G026082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01LogY ^ 2) 5 q11EdgeS004G026082F01LogP5 q11EdgeS004G026082F01LogP6 q11EdgeS004G026082F01LogP5_exact hBridge19
def q11EdgeS004G026082F01LogPositive : QI := ⟨((1402020883965 : Rat) / 549755813888), ((1402020883967 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082F01LogPositive_exact : logPos q11EdgeS004G026082F01LogArgument q11EdgeS004G026082F01LogK = q11EdgeS004G026082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082F01LogArgument q11EdgeS004G026082F01LogK q11EdgeS004G026082F01LogDown q11EdgeS004G026082F01LogUp q11EdgeS004G026082F01LogY q11EdgeS004G026082F01LogH0 q11EdgeS004G026082F01LogP6 q11EdgeS004G026082F01LogPositive
    q11EdgeS004G026082F01LogDown_exact q11EdgeS004G026082F01LogUp_exact q11EdgeS004G026082F01LogY_exact q11EdgeS004G026082F01LogH0_exact q11EdgeS004G026082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F01LogDown = N3.frac (55020457601) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G026082F01LogUp = N3.frac (880327321617) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082F01LogY = N3.frac (-13699019135) (123739934337) := rfl
  have hBridge7 : q11EdgeS004G026082F01LogH0 = N3.frac (65068877150116603037717400381533176335737192329060198590873481372466708999919611043444957464369174455224440853148) (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373) := rfl
  have hBridge8 : q11EdgeS004G026082F01LogP6 = N3.frac (43679098631509117259747997558377800995625523465332427298274175178444627002965662753512564470769907907466771632793212890625) (12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (55020457601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55020457600 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (123739934337 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123739934336 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13699019135 : Int) * 1 < (0 : Int) * 123739934337 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13699019134 rfl
  have hBridge16 : q11EdgeS004G026082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082F01LogY) = N3.frac (13699019135) (123739934337) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13699019135) (123739934337))
  have hInt18 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13699019135 : Int) * (65068877150116603037717400381533176335737192329060198590873481372466708999919611043444957464369174455224440853148 : Int) * (8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 : Int) = (-891379793172411612494889794549079283260592982046970877063275857685487508740375465145909788623654401566272815966950176986980 : Int) * 123739934337 * 64802168251901370514042138298778308351782679782725371647342526928861077677779016682081524978884351258495075671373 := rfl
  have hBridge22 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0) = N3.frac (-891379793172411612494889794549079283260592982046970877063275857685487508740375465145909788623654401566272815966950176986980) (8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-891379793172411612494889794549079283260592982046970877063275857685487508740375465145909788623654401566272815966950176986980 : Int) * (8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 : Int) = (-1782759586344823224989779589098158566521185964093941754126551715370975017480750930291819577247308803132545631933900353973960 : Int) * 1 * 8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) = N3.frac (-1782759586344823224989779589098158566521185964093941754126551715370975017480750930291819577247308803132545631933900353973960) (8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1594514437528036760693918849739643434676204714244201537021258775241580020507198876361117735462428482199018022098283772200085837147479074374663297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13699019135 : Int) * (43679098631509117259747997558377800995625523465332427298274175178444627002965662753512564470769907907466771632793212890625 : Int) * (1594514437528036760693918849739643434676204714244201537021258775241580020507198876361117735462428482199018022098283772200085837147479074374663297 : Int) = (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375 : Int) * 123739934337 * 12886013283193203289229242204617539328250279821741760724506976147916234209882704055997366772406035709524331797272366061867290751086081 := rfl
  have hBridge32 : ((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) = N3.frac (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375) (1594514437528036760693918849739643434676204714244201537021258775241580020507198876361117735462428482199018022098283772200085837147479074374663297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (123739934337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13699019135 : Int) * (-13699019135 : Int) * (15311571349725071629569 : Int) = (187663125261096148225 : Int) * 123739934337 * 123739934337 := rfl
  have hBridge37 : (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) = N3.frac (187663125261096148225) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082F01LogY ^ 2) = (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogY) := pow_two q11EdgeS004G026082F01LogY
  have hBridge39 : (q11EdgeS004G026082F01LogY ^ 2) = N3.frac (187663125261096148225) (15311571349725071629569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15311571349725071629569 - (187663125261096148225 : Int) * 1) * (15311571349725071629569 : Int) = (15123908224463975481344 : Int) * 1 * 15311571349725071629569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2)) = N3.frac (15123908224463975481344) (15311571349725071629569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1594514437528036760693918849739643434676204714244201537021258775241580020507198876361117735462428482199018022098283772200085837147479074374663297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15311571349725071629569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1574971599253255569654705037320747867432381156360393673151255365995979237588938172461824125977495095951162149291820358903611190759626492054863872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15123908224463975481344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375 : Int) * 15311571349725071629569 * (1574971599253255569654705037320747867432381156360393673151255365995979237588938172461824125977495095951162149291820358903611190759626492054863872 : Int) = (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375 : Int) * 1594514437528036760693918849739643434676204714244201537021258775241580020507198876361117735462428482199018022098283772200085837147479074374663297 * (15123908224463975481344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))) = N3.frac (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375) (1574971599253255569654705037320747867432381156360393673151255365995979237588938172461824125977495095951162149291820358903611190759626492054863872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1574971599253255569654705037320747867432381156360393673151255365995979237588938172461824125977495095951162149291820358903611190759626492054863872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (787485799626627784827352518660373933716190578180196836575627682997989618794469086230912062988747547975581074645910179451805595379813246027431936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375 : Int) * (787485799626627784827352518660373933716190578180196836575627682997989618794469086230912062988747547975581074645910179451805595379813246027431936 : Int) = (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375 : Int) * 1 * 1574971599253255569654705037320747867432381156360393673151255365995979237588938172461824125977495095951162149291820358903611190759626492054863872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2)))) = N3.frac (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375) (787485799626627784827352518660373933716190578180196836575627682997989618794469086230912062988747547975581074645910179451805595379813246027431936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G026082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G026082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G026082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((880327321617 : Int) * 68719476736 - (55020457601 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G026082F01LogUp - q11EdgeS004G026082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (880327321616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55020457601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (880327321616 : Int) = (1 : Int) * 1099511627776 * (55020457601 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082F01LogUp - q11EdgeS004G026082F01LogDown) / q11EdgeS004G026082F01LogDown) = N3.frac (1) (880327321616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (787485799626627784827352518660373933716190578180196836575627682997989618794469086230912062988747547975581074645910179451805595379813246027431936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (60636406571250339431706143936848792896146674519875156416323331590845200647174119639780228850133561194119742747735083817789030844245619944112259072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1782759586344823224989779589098158566521185964093941754126551715370975017480750930291819577247308803132545631933900353973960 : Int) * 787485799626627784827352518660373933716190578180196836575627682997989618794469086230912062988747547975581074645910179451805595379813246027431936 - (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375 : Int) * 8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701) * (60636406571250339431706143936848792896146674519875156416323331590845200647174119639780228850133561194119742747735083817789030844245619944112259072 : Int) = (-13481146185127307186934399634210757227853971673885388152025822868696300583527845720632735978012990890655809123639918275011952225187003678478322995 : Int) * 8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 * 787485799626627784827352518660373933716190578180196836575627682997989618794469086230912062988747547975581074645910179451805595379813246027431936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))))) = N3.frac (-13481146185127307186934399634210757227853971673885388152025822868696300583527845720632735978012990890655809123639918275011952225187003678478322995) (60636406571250339431706143936848792896146674519875156416323331590845200647174119639780228850133561194119742747735083817789030844245619944112259072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (60636406571250339431706143936848792896146674519875156416323331590845200647174119639780228850133561194119742747735083817789030844245619944112259072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (28913691793084306445935317963051220367501580486238077362214723391935921023928699321642031121317654225406524061076681050200000211832818958336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13481146185127307186934399634210757227853971673885388152025822868696300583527845720632735978012990890655809123639918275011952225187003678478322995 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 60636406571250339431706143936848792896146674519875156416323331590845200647174119639780228850133561194119742747735083817789030844245619944112259072) * (28913691793084306445935317963051220367501580486238077362214723391935921023928699321642031121317654225406524061076681050200000211832818958336000000000000000000000 : Int) = (73737464347585461604824256362154240193068205332820458974979499662350903084550974441660801927743510566262601912737900772934104523894173234755057571390423037441073 : Int) * 60636406571250339431706143936848792896146674519875156416323331590845200647174119639780228850133561194119742747735083817789030844245619944112259072 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))))) + ((q11EdgeS004G026082F01LogK : Rat) * L2.lo)) = N3.frac (73737464347585461604824256362154240193068205332820458974979499662350903084550974441660801927743510566262601912737900772934104523894173234755057571390423037441073) (28913691793084306445935317963051220367501580486238077362214723391935921023928699321642031121317654225406524061076681050200000211832818958336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (787485799626627784827352518660373933716190578180196836575627682997989618794469086230912062988747547975581074645910179451805595379813246027431936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1782759586344823224989779589098158566521185964093941754126551715370975017480750930291819577247308803132545631933900353973960 : Int) * 787485799626627784827352518660373933716190578180196836575627682997989618794469086230912062988747547975581074645910179451805595379813246027431936 + (598360807952595711268246583830150775398296097245980430695054278245854984851564315808325409147998116606575113974309416886800537109375 : Int) * 8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701) * (20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024 : Int) = (-4493715395011719874169899964891815751314709484824683517683313960789754074892661350988531691126169592549005804560835235819969524995478798587826415 : Int) * 8018616044385501662807882129541900762769527493208334914546085802724924022043431968237195505367974936243023977013541210634701 * 787485799626627784827352518660373933716190578180196836575627682997989618794469086230912062988747547975581074645910179451805595379813246027431936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))))) = N3.frac (-4493715395011719874169899964891815751314709484824683517683313960789754074892661350988531691126169592549005804560835235819969524995478798587826415) (20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (880327321616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4493715395011719874169899964891815751314709484824683517683313960789754074892661350988531691126169592549005804560835235819969524995478798587826415 : Int) * 880327321616 + (1 : Int) * 20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024) * (20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024 : Int) = (-4493715394988760078390022222186273435796439285332835134370845520408027146087652380082690808862716482238130041362894253760358181496262606456000751 : Int) * 20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024 * 880327321616 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))))) + ((q11EdgeS004G026082F01LogUp - q11EdgeS004G026082F01LogDown) / q11EdgeS004G026082F01LogDown)) = N3.frac (-4493715394988760078390022222186273435796439285332835134370845520408027146087652380082690808862716482238130041362894253760358181496262606456000751) (20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9637897264361435481978439321017073455833860162079359120738241130645307007976233107214010373772551408468841353692227016733333403944272986112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4493715394988760078390022222186273435796439285332835134370845520408027146087652380082690808862716482238130041362894253760358181496262606456000751 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024) * (9637897264361435481978439321017073455833860162079359120738241130645307007976233107214010373772551408468841353692227016733333403944272986112000000000000000000000 : Int) = (24579154782554081746337775782321521029085294619205692466226272691321411272128808825655917873125822797387327836585662180625225674658277731258792139901089816664389 : Int) * 20212135523750113143902047978949597632048891506625052138774443863615066882391373213260076283377853731373247582578361272596343614748539981370753024 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))))) + ((q11EdgeS004G026082F01LogUp - q11EdgeS004G026082F01LogDown) / q11EdgeS004G026082F01LogDown)) + ((q11EdgeS004G026082F01LogK : Rat) * L2.hi)) = N3.frac (24579154782554081746337775782321521029085294619205692466226272691321411272128808825655917873125822797387327836585662180625225674658277731258792139901089816664389) (9637897264361435481978439321017073455833860162079359120738241130645307007976233107214010373772551408468841353692227016733333403944272986112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28913691793084306445935317963051220367501580486238077362214723391935921023928699321642031121317654225406524061076681050200000211832818958336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2804041767930 : Int) * 28913691793084306445935317963051220367501580486238077362214723391935921023928699321642031121317654225406524061076681050200000211832818958336000000000000000000000 ≤ (73737464347585461604824256362154240193068205332820458974979499662350903084550974441660801927743510566262601912737900772934104523894173234755057571390423037441073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25206350194303423620102420227750893580219203106454169781557540188375386274928420411150572002704486570000356398408154577735722179166276003597361514084367910043648 rfl
  have hInt115 : (73737464347585461604824256362154240193068205332820458974979499662350903084550974441660801927743510566262601912737900772934104523894173234755057571390423037441073 : Int) * 1099511627776 < ((2804041767930 : Int)+1) * 28913691793084306445935317963051220367501580486238077362214723391935921023928699321642031121317654225406524061076681050200000211832818958336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3707341598780882825832897735300326787282377379783907580657183203560534749000278910491459118613167655406167662668526472464278032666542954738638485915632089956351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))))) + ((q11EdgeS004G026082F01LogK : Rat) * L2.lo))) = N3.frac (2804041767930) 1099511627776 := root129_rdn_cert (2804041767930 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9637897264361435481978439321017073455833860162079359120738241130645307007976233107214010373772551408468841353692227016733333403944272986112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2804041767934 : Int)-1) * 9637897264361435481978439321017073455833860162079359120738241130645307007976233107214010373772551408468841353692227016733333403944272986112000000000000000000000 < (24579154782554081746337775782321521029085294619205692466226272691321411272128808825655917873125822797387327836585662180625225674658277731258792139901089816664389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7629924476277622846768654111683685506480921343242926676537808424670278242753666907758082983571531608004749121161038542646681461181187307785583957039760082468863 rfl
  have hInt119 : (24579154782554081746337775782321521029085294619205692466226272691321411272128808825655917873125822797387327836585662180625225674658277731258792139901089816664389 : Int) * 1099511627776 ≤ (2804041767934 : Int) * 9637897264361435481978439321017073455833860162079359120738241130645307007976233107214010373772551408468841353692227016733333403944272986112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2007972788083812635209785209333387949352938818836432444200432705975028765222566199455927390201019800464092232531188474086651942763085678326416042960239917531136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))))) + ((q11EdgeS004G026082F01LogUp - q11EdgeS004G026082F01LogDown) / q11EdgeS004G026082F01LogDown)) + ((q11EdgeS004G026082F01LogK : Rat) * L2.hi))) = N3.frac (2804041767934) 1099511627776 := root129_rup_cert (2804041767934 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082F01LogPositive.lo = N3.frac (1402020883965) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G026082F01LogPositive.hi = N3.frac (1402020883967) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2804041767930 : Int) * 549755813888 = (1402020883965 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))))) + ((q11EdgeS004G026082F01LogK : Rat) * L2.lo))) = q11EdgeS004G026082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2804041767934 : Int) * 549755813888 = (1402020883967 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082F01LogY * q11EdgeS004G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F01LogY) * q11EdgeS004G026082F01LogP6) / ((1 : Rat) - (q11EdgeS004G026082F01LogY ^ 2))))) + ((q11EdgeS004G026082F01LogUp - q11EdgeS004G026082F01LogDown) / q11EdgeS004G026082F01LogDown)) + ((q11EdgeS004G026082F01LogK : Rat) * L2.hi))) = q11EdgeS004G026082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082F01LogValue : QI := ⟨((1402020883965 : Rat) / 549755813888), ((1402020883967 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082F01LogValue_exact : logI q11EdgeS004G026082F01LogArgument = q11EdgeS004G026082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082F01LogArgument q11EdgeS004G026082F01LogK q11EdgeS004G026082F01LogPositive q11EdgeS004G026082F01LogValue q11EdgeS004G026082F01LogK_exact q11EdgeS004G026082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F01LogArgument = N3.frac (463537669567297197412941686831668861295791961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (463537669567297197412941686831668861295791961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463537669567297197412941686831668861295791960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F01LogPositive.lo = N3.frac (1402020883965) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G026082F01LogPositive.hi = N3.frac (1402020883967) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G026082F01LogValue.lo = N3.frac (1402020883965) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G026082F01LogValue.hi = N3.frac (1402020883967) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1402020883965 : Int) * 549755813888 = (1402020883965 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G026082F01LogPositive.lo = q11EdgeS004G026082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1402020883967 : Int) * 549755813888 = (1402020883967 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G026082F01LogPositive.hi = q11EdgeS004G026082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082F01AtanMagnitude : Rat := ((20902509081738248511781 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082F01AtanReduced : Rat := ((5159727091150000000000 : Rat) / 20902509081738248511781)
def q11EdgeS004G026082F01AtanRatio : Rat := ((-263600717138248511781 : Rat) / 88769763418102994047124)
def q11EdgeS004G026082F01AtanDown : Rat := ((-816246553 : Rat) / 274877906944)
def q11EdgeS004G026082F01AtanUp : Rat := ((-3264986211 : Rat) / 1099511627776)
def q11EdgeS004G026082F01AtanIndex : Nat := 1
theorem q11EdgeS004G026082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082F01AtanArgument = q11EdgeS004G026082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082F01AtanArgument = N3.frac (20902509081738248511781) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (20902509081738248511781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20902509081738248511781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082F01AtanMagnitude = N3.frac (20902509081738248511781) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20902509081738248511781 : Int) * 5159727091150000000000 = (20902509081738248511781 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082F01AtanArgument = q11EdgeS004G026082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082F01AtanMagnitude = q11EdgeS004G026082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G026082F01AtanMagnitude = N3.frac (20902509081738248511781) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (20902509081738248511781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15742781990588248511780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (20902509081738248511781 : Int) = (5159727091150000000000 : Int) * 1 * (20902509081738248511781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082F01AtanMagnitude) = N3.frac (5159727091150000000000) (20902509081738248511781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082F01AtanReduced = N3.frac (5159727091150000000000) (20902509081738248511781) := rfl
  have hInt14 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 20902509081738248511781 = (5159727091150000000000 : Int) * 20902509081738248511781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082F01AtanMagnitude) = q11EdgeS004G026082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082F01AtanIndex_exact : atIdx q11EdgeS004G026082F01AtanReduced = q11EdgeS004G026082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G026082F01AtanReduced = N3.frac (5159727091150000000000) (20902509081738248511781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20902509081738248511781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20902509081738248511780 rfl
  have hInt12 : (1 : Int) * 20902509081738248511781 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20375307647461751488219 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20902509081738248511781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20902509081738248511780 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5159727091150000000000 : Int) * 8 < (3 : Int) * 20902509081738248511781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21429710516014745535342 rfl
  have hBridge25 : q11EdgeS004G026082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G026082F01AtanIndex]
theorem q11EdgeS004G026082F01AtanRatio_exact : (q11EdgeS004G026082F01AtanReduced - (q11EdgeS004G026082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082F01AtanReduced * ((q11EdgeS004G026082F01AtanIndex : Rat) / 4)) = q11EdgeS004G026082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G026082F01AtanReduced = N3.frac (5159727091150000000000) (20902509081738248511781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G026082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G026082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83610036326952994047124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 4 - (1 : Int) * 20902509081738248511781) * (83610036326952994047124 : Int) = (-263600717138248511781 : Int) * 20902509081738248511781 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082F01AtanReduced - ((q11EdgeS004G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-263600717138248511781) (83610036326952994047124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (1 : Int) * (20902509081738248511781 : Int) = (1289931772787500000000 : Int) * 20902509081738248511781 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082F01AtanReduced * ((q11EdgeS004G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1289931772787500000000) (20902509081738248511781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20902509081738248511781 + (1289931772787500000000 : Int) * 1) * (20902509081738248511781 : Int) = (22192440854525748511781 : Int) * 1 * 20902509081738248511781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082F01AtanReduced * ((q11EdgeS004G026082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (22192440854525748511781) (20902509081738248511781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (83610036326952994047124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20902509081738248511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88769763418102994047124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22192440854525748511781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-263600717138248511781 : Int) * 20902509081738248511781 * (88769763418102994047124 : Int) = (-263600717138248511781 : Int) * 83610036326952994047124 * (22192440854525748511781 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082F01AtanReduced - ((q11EdgeS004G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F01AtanReduced * ((q11EdgeS004G026082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-263600717138248511781) (88769763418102994047124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082F01AtanRatio = N3.frac (-263600717138248511781) (88769763418102994047124) := rfl
  have hInt35 : (88769763418102994047124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (88769763418102994047124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-263600717138248511781 : Int) * 88769763418102994047124 = (-263600717138248511781 : Int) * 88769763418102994047124 := rfl
  have hBridge38 : ((q11EdgeS004G026082F01AtanReduced - ((q11EdgeS004G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F01AtanReduced * ((q11EdgeS004G026082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082F01AtanDown_exact : rdn q11EdgeS004G026082F01AtanRatio = q11EdgeS004G026082F01AtanDown := by
  have hBridge1 : q11EdgeS004G026082F01AtanRatio = N3.frac (-263600717138248511781) (88769763418102994047124) := rfl
  have hInt2 : 0 < (88769763418102994047124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-3264986212 : Int) * 88769763418102994047124 ≤ (-263600717138248511781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19011705141841115425232 rfl
  have hInt4 : (-263600717138248511781 : Int) * 1099511627776 < ((-3264986212 : Int)+1) * 88769763418102994047124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69758058276261878621891 rfl
  have hBridge5 : (rdn q11EdgeS004G026082F01AtanRatio) = N3.frac (-3264986212) 1099511627776 := root129_rdn_cert (-3264986212 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-3264986212 : Int) * 274877906944 = (-816246553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082F01AtanRatio) = q11EdgeS004G026082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082F01AtanUp_exact : rup q11EdgeS004G026082F01AtanRatio = q11EdgeS004G026082F01AtanUp := by
  have hBridge1 : q11EdgeS004G026082F01AtanRatio = N3.frac (-263600717138248511781) (88769763418102994047124) := rfl
  have hInt2 : 0 < (88769763418102994047124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-3264986211 : Int)-1) * 88769763418102994047124 < (-263600717138248511781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19011705141841115425231 rfl
  have hInt4 : (-263600717138248511781 : Int) * 1099511627776 ≤ (-3264986211 : Int) * 88769763418102994047124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69758058276261878621892 rfl
  have hBridge5 : (rup q11EdgeS004G026082F01AtanRatio) = N3.frac (-3264986211) 1099511627776 := root129_rup_cert (-3264986211 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F01AtanUp = N3.frac (-3264986211) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-3264986211 : Int) * 1099511627776 = (-3264986211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082F01AtanRatio) = q11EdgeS004G026082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082F01AtanH0 : Rat := ((8532971886123781672425747530825511858925389137543687930799773382386287940654740347942221622737823152265754055123365813 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G026082F01AtanH1 : Rat := ((37644225678023349055791436682946200150236021607685966748250094797522939550302323620263756065403 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G026082F01AtanH2 : Rat := ((298930005844966441007334832571850791140546250754084321263553582788640853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G026082F01AtanH3 : Rat := ((565186210077593253678540827370469844052855678559 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G026082F01AtanH4 : Rat := ((831130504659139998174215 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G026082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F01AtanP1 : Rat := ((666258435284381809 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G026082F01AtanP2 : Rat := ((443900302587592783094490843290112481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G026082F01AtanP3 : Rat := ((295752321024273189147336942984056516513804934160258129 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G026082F01AtanP4 : Rat := ((197047478637356432082595238490160572022375181653325840873188217631975361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G026082F01AtanP5 : Rat := ((131284544793657747410313971468340216950950765683383429920505828833882714906086884404608049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G026082F01AtanP6 : Rat := ((87469435391244745057383011424541157457441906030226592538744088968658746405704546536264318813299639910580641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G026082F01AtanH6_exact : hsum (-q11EdgeS004G026082F01AtanDown ^ 2) 6 0 = q11EdgeS004G026082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge8 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (-666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082F01AtanH5_exact : hsum (-q11EdgeS004G026082F01AtanDown ^ 2) 5 1 = q11EdgeS004G026082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge8 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (-666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-666258435284381809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH6)) = q11EdgeS004G026082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F01AtanDown ^ 2) 5 0 q11EdgeS004G026082F01AtanH6 q11EdgeS004G026082F01AtanH5 q11EdgeS004G026082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5fd1003a9146395d : q11EdgeS004G026082F01AtanH4 = N3.frac (831130504659139998174215) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanH4_exact : hsum (-q11EdgeS004G026082F01AtanDown ^ 2) 4 2 = q11EdgeS004G026082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge8 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (-666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F01AtanH4 = N3.frac (831130504659139998174215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5fd1003a9146395d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-666258435284381809 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-666258435284381809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH5) = N3.frac (-666258435284381809) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-666258435284381809 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831130504659139998174215 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH5)) = N3.frac (831130504659139998174215) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831130504659139998174215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831130504659139998174215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH5)) = q11EdgeS004G026082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F01AtanDown ^ 2) 4 1 q11EdgeS004G026082F01AtanH5 q11EdgeS004G026082F01AtanH4 q11EdgeS004G026082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b68635ca83aab14 : q11EdgeS004G026082F01AtanH3 = N3.frac (565186210077593253678540827370469844052855678559) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanH3_exact : hsum (-q11EdgeS004G026082F01AtanDown ^ 2) 3 3 = q11EdgeS004G026082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge8 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (-666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F01AtanH3 = N3.frac (565186210077593253678540827370469844052855678559) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b68635ca83aab14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F01AtanH4 = N3.frac (831130504659139998174215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5fd1003a9146395d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-666258435284381809 : Int) * (831130504659139998174215 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-553747709551317220059504504318564958854935 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH4) = N3.frac (-553747709551317220059504504318564958854935) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-553747709551317220059504504318564958854935 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565186210077593253678540827370469844052855678559 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH4)) = N3.frac (565186210077593253678540827370469844052855678559) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565186210077593253678540827370469844052855678559 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565186210077593253678540827370469844052855678559 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH4)) = q11EdgeS004G026082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F01AtanDown ^ 2) 3 2 q11EdgeS004G026082F01AtanH4 q11EdgeS004G026082F01AtanH3 q11EdgeS004G026082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40ef5d49766133c2 : q11EdgeS004G026082F01AtanH2 = N3.frac (298930005844966441007334832571850791140546250754084321263553582788640853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanH2_exact : hsum (-q11EdgeS004G026082F01AtanDown ^ 2) 2 4 = q11EdgeS004G026082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge8 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (-666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F01AtanH2 = N3.frac (298930005844966441007334832571850791140546250754084321263553582788640853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40ef5d49766133c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F01AtanH3 = N3.frac (565186210077593253678540827370469844052855678559) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b68635ca83aab14
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-666258435284381809 : Int) * (565186210077593253678540827370469844052855678559 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-376560079970607186606142604574753748481320609109281384649530933231 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH3) = N3.frac (-376560079970607186606142604574753748481320609109281384649530933231) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-376560079970607186606142604574753748481320609109281384649530933231 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298930005844966441007334832571850791140546250754084321263553582788640853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH3)) = N3.frac (298930005844966441007334832571850791140546250754084321263553582788640853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298930005844966441007334832571850791140546250754084321263553582788640853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298930005844966441007334832571850791140546250754084321263553582788640853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH3)) = q11EdgeS004G026082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F01AtanDown ^ 2) 2 3 q11EdgeS004G026082F01AtanH3 q11EdgeS004G026082F01AtanH2 q11EdgeS004G026082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb28fb98e779cd93 : q11EdgeS004G026082F01AtanH1 = N3.frac (37644225678023349055791436682946200150236021607685966748250094797522939550302323620263756065403) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanH1_exact : hsum (-q11EdgeS004G026082F01AtanDown ^ 2) 1 5 = q11EdgeS004G026082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge8 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (-666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F01AtanH1 = N3.frac (37644225678023349055791436682946200150236021607685966748250094797522939550302323620263756065403) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fb28fb98e779cd93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F01AtanH2 = N3.frac (298930005844966441007334832571850791140546250754084321263553582788640853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40ef5d49766133c2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-666258435284381809 : Int) * (298930005844966441007334832571850791140546250754084321263553582788640853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-199164637953818449439638859108265995114307260535163505780706546026869324138710005427443077 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH2) = N3.frac (-199164637953818449439638859108265995114307260535163505780706546026869324138710005427443077) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-199164637953818449439638859108265995114307260535163505780706546026869324138710005427443077 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37644225678023349055791436682946200150236021607685966748250094797522939550302323620263756065403 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH2)) = N3.frac (37644225678023349055791436682946200150236021607685966748250094797522939550302323620263756065403) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37644225678023349055791436682946200150236021607685966748250094797522939550302323620263756065403 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37644225678023349055791436682946200150236021607685966748250094797522939550302323620263756065403 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH2)) = q11EdgeS004G026082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F01AtanDown ^ 2) 1 4 q11EdgeS004G026082F01AtanH2 q11EdgeS004G026082F01AtanH1 q11EdgeS004G026082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2d73f435fc4802ea : q11EdgeS004G026082F01AtanH0 = N3.frac (8532971886123781672425747530825511858925389137543687930799773382386287940654740347942221622737823152265754055123365813) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanH0_exact : hsum (-q11EdgeS004G026082F01AtanDown ^ 2) 0 6 = q11EdgeS004G026082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge8 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (-666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F01AtanH0 = N3.frac (8532971886123781672425747530825511858925389137543687930799773382386287940654740347942221622737823152265754055123365813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2d73f435fc4802ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F01AtanH1 = N3.frac (37644225678023349055791436682946200150236021607685966748250094797522939550302323620263756065403) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fb28fb98e779cd93
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-666258435284381809 : Int) * (37644225678023349055791436682946200150236021607685966748250094797522939550302323620263756065403 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-25080782897731983432090861839505737191898216485363227778907970676180485124325092180413085691391196431319027454027 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH1) = N3.frac (-25080782897731983432090861839505737191898216485363227778907970676180485124325092180413085691391196431319027454027) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-25080782897731983432090861839505737191898216485363227778907970676180485124325092180413085691391196431319027454027 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532971886123781672425747530825511858925389137543687930799773382386287940654740347942221622737823152265754055123365813 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH1)) = N3.frac (8532971886123781672425747530825511858925389137543687930799773382386287940654740347942221622737823152265754055123365813) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532971886123781672425747530825511858925389137543687930799773382386287940654740347942221622737823152265754055123365813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532971886123781672425747530825511858925389137543687930799773382386287940654740347942221622737823152265754055123365813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F01AtanDown ^ 2)) * q11EdgeS004G026082F01AtanH1)) = q11EdgeS004G026082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F01AtanDown ^ 2) 0 5 q11EdgeS004G026082F01AtanH1 q11EdgeS004G026082F01AtanH0 q11EdgeS004G026082F01AtanH1_exact hBridge33
theorem q11EdgeS004G026082F01AtanP0_exact : (q11EdgeS004G026082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_21431bbdd912d49d : q11EdgeS004G026082F01AtanP1 = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanP1_exact : (q11EdgeS004G026082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G026082F01AtanP1 = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21431bbdd912d49d
  have hBridge2 : q11EdgeS004G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge10 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (666258435284381809 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F01AtanP0 * (q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (666258435284381809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (666258435284381809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F01AtanP0 * (q11EdgeS004G026082F01AtanDown ^ 2)) = q11EdgeS004G026082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01AtanDown ^ 2) 0 q11EdgeS004G026082F01AtanP0 q11EdgeS004G026082F01AtanP1 q11EdgeS004G026082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c2d3053cd73587ed : q11EdgeS004G026082F01AtanP2 = N3.frac (443900302587592783094490843290112481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanP2_exact : (q11EdgeS004G026082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G026082F01AtanP2 = N3.frac (443900302587592783094490843290112481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c2d3053cd73587ed
  have hBridge2 : q11EdgeS004G026082F01AtanP1 = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21431bbdd912d49d
  have hBridge3 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge10 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (666258435284381809 : Int) * (666258435284381809 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (443900302587592783094490843290112481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F01AtanP1 * (q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (443900302587592783094490843290112481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443900302587592783094490843290112481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (443900302587592783094490843290112481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F01AtanP1 * (q11EdgeS004G026082F01AtanDown ^ 2)) = q11EdgeS004G026082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01AtanDown ^ 2) 1 q11EdgeS004G026082F01AtanP1 q11EdgeS004G026082F01AtanP2 q11EdgeS004G026082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_692ca275df84d377 : q11EdgeS004G026082F01AtanP3 = N3.frac (295752321024273189147336942984056516513804934160258129) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanP3_exact : (q11EdgeS004G026082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G026082F01AtanP3 = N3.frac (295752321024273189147336942984056516513804934160258129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_692ca275df84d377
  have hBridge2 : q11EdgeS004G026082F01AtanP2 = N3.frac (443900302587592783094490843290112481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c2d3053cd73587ed
  have hBridge3 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge10 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443900302587592783094490843290112481 : Int) * (666258435284381809 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (295752321024273189147336942984056516513804934160258129 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F01AtanP2 * (q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (295752321024273189147336942984056516513804934160258129) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295752321024273189147336942984056516513804934160258129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (295752321024273189147336942984056516513804934160258129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F01AtanP2 * (q11EdgeS004G026082F01AtanDown ^ 2)) = q11EdgeS004G026082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01AtanDown ^ 2) 2 q11EdgeS004G026082F01AtanP2 q11EdgeS004G026082F01AtanP3 q11EdgeS004G026082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2cb8a31a822e7d9 : q11EdgeS004G026082F01AtanP4 = N3.frac (197047478637356432082595238490160572022375181653325840873188217631975361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanP4_exact : (q11EdgeS004G026082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G026082F01AtanP4 = N3.frac (197047478637356432082595238490160572022375181653325840873188217631975361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a2cb8a31a822e7d9
  have hBridge2 : q11EdgeS004G026082F01AtanP3 = N3.frac (295752321024273189147336942984056516513804934160258129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_692ca275df84d377
  have hBridge3 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge10 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (295752321024273189147336942984056516513804934160258129 : Int) * (666258435284381809 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (197047478637356432082595238490160572022375181653325840873188217631975361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F01AtanP3 * (q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (197047478637356432082595238490160572022375181653325840873188217631975361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197047478637356432082595238490160572022375181653325840873188217631975361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (197047478637356432082595238490160572022375181653325840873188217631975361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F01AtanP3 * (q11EdgeS004G026082F01AtanDown ^ 2)) = q11EdgeS004G026082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01AtanDown ^ 2) 3 q11EdgeS004G026082F01AtanP3 q11EdgeS004G026082F01AtanP4 q11EdgeS004G026082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01821fde7714d91a : q11EdgeS004G026082F01AtanP5 = N3.frac (131284544793657747410313971468340216950950765683383429920505828833882714906086884404608049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanP5_exact : (q11EdgeS004G026082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G026082F01AtanP5 = N3.frac (131284544793657747410313971468340216950950765683383429920505828833882714906086884404608049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_01821fde7714d91a
  have hBridge2 : q11EdgeS004G026082F01AtanP4 = N3.frac (197047478637356432082595238490160572022375181653325840873188217631975361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a2cb8a31a822e7d9
  have hBridge3 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge10 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (197047478637356432082595238490160572022375181653325840873188217631975361 : Int) * (666258435284381809 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (131284544793657747410313971468340216950950765683383429920505828833882714906086884404608049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F01AtanP4 * (q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (131284544793657747410313971468340216950950765683383429920505828833882714906086884404608049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131284544793657747410313971468340216950950765683383429920505828833882714906086884404608049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (131284544793657747410313971468340216950950765683383429920505828833882714906086884404608049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F01AtanP4 * (q11EdgeS004G026082F01AtanDown ^ 2)) = q11EdgeS004G026082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01AtanDown ^ 2) 4 q11EdgeS004G026082F01AtanP4 q11EdgeS004G026082F01AtanP5 q11EdgeS004G026082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e6906c80e5ea1a4c : q11EdgeS004G026082F01AtanP6 = N3.frac (87469435391244745057383011424541157457441906030226592538744088968658746405704546536264318813299639910580641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanP6_exact : (q11EdgeS004G026082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G026082F01AtanP6 = N3.frac (87469435391244745057383011424541157457441906030226592538744088968658746405704546536264318813299639910580641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e6906c80e5ea1a4c
  have hBridge2 : q11EdgeS004G026082F01AtanP5 = N3.frac (131284544793657747410313971468340216950950765683383429920505828833882714906086884404608049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_01821fde7714d91a
  have hBridge3 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-816246553 : Int) * (-816246553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666258435284381809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F01AtanDown ^ 2) = (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanDown) := pow_two q11EdgeS004G026082F01AtanDown
  have hBridge10 : (q11EdgeS004G026082F01AtanDown ^ 2) = N3.frac (666258435284381809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131284544793657747410313971468340216950950765683383429920505828833882714906086884404608049 : Int) * (666258435284381809 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (87469435391244745057383011424541157457441906030226592538744088968658746405704546536264318813299639910580641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F01AtanP5 * (q11EdgeS004G026082F01AtanDown ^ 2)) = N3.frac (87469435391244745057383011424541157457441906030226592538744088968658746405704546536264318813299639910580641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87469435391244745057383011424541157457441906030226592538744088968658746405704546536264318813299639910580641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (87469435391244745057383011424541157457441906030226592538744088968658746405704546536264318813299639910580641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F01AtanP5 * (q11EdgeS004G026082F01AtanDown ^ 2)) = q11EdgeS004G026082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F01AtanDown ^ 2) 5 q11EdgeS004G026082F01AtanP5 q11EdgeS004G026082F01AtanP6 q11EdgeS004G026082F01AtanP5_exact hBridge19
def q11EdgeS004G026082F01AtanSeries : QI := ⟨((-6841395502199289671231695700310527969270204901045837634474528237982157191880289509479902055109050247146591955216302774229639955507998040755854016919297 : Rat) / (45045 * 2 ^ 494)), ((-6841395500103900849734376507683198571373876838122752131571259781875942544770443306539666460216161925189263632026260404832050551717252060364991068752127 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G026082F01AtanShifted : QI := ⟨((53173639106727011818913258567894767634556009159452216976213296868069850129153501051669548078180967450340405578944816317460697259405409427175158368570190512672115434191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((53173639106926843669547368822232424881346616814223836832286268782955516267533640933548573435831548427623380917793948702057714284184221998853075031449356065318296968497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G026082F01AtanPositive : QI := ⟨((291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G026082F01AtanValue : QI := ⟨((91313557133 : Rat) / 68719476736), ((730508457065 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c1b4b5e7d0da2e10 : q11EdgeS004G026082F01AtanSeries.lo = N3.frac (-6841395502199289671231695700310527969270204901045837634474528237982157191880289509479902055109050247146591955216302774229639955507998040755854016919297) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d41892963cb3387c : q11EdgeS004G026082F01AtanSeries.hi = N3.frac (-6841395500103900849734376507683198571373876838122752131571259781875942544770443306539666460216161925189263632026260404832050551717252060364991068752127) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanSeries_exact : atser q11EdgeS004G026082F01AtanRatio = q11EdgeS004G026082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082F01AtanRatio q11EdgeS004G026082F01AtanDown q11EdgeS004G026082F01AtanUp q11EdgeS004G026082F01AtanH0 q11EdgeS004G026082F01AtanP6 q11EdgeS004G026082F01AtanSeries
    q11EdgeS004G026082F01AtanDown_exact q11EdgeS004G026082F01AtanUp_exact q11EdgeS004G026082F01AtanH0_exact q11EdgeS004G026082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F01AtanDown = N3.frac (-816246553) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G026082F01AtanUp = N3.frac (-3264986211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082F01AtanH0 = N3.frac (8532971886123781672425747530825511858925389137543687930799773382386287940654740347942221622737823152265754055123365813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2d73f435fc4802ea
  have hBridge7 : q11EdgeS004G026082F01AtanP6 = N3.frac (87469435391244745057383011424541157457441906030226592538744088968658746405704546536264318813299639910580641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e6906c80e5ea1a4c
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-816246553 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816246552 rfl
  have hBridge11 : q11EdgeS004G026082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-816246553 : Int) * (8532971886123781672425747530825511858925389137543687930799773382386287940654740347942221622737823152265754055123365813 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-6965008888894445321442091570484585299308471167703678160423017556553958446024900372117859042721814570760515887440219334619292589 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanH0) = N3.frac (-6965008888894445321442091570484585299308471167703678160423017556553958446024900372117859042721814570760515887440219334619292589) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G026082F01AtanDown) = N3.frac (816246553) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-816246553) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (816246553 : Int) * (87469435391244745057383011424541157457441906030226592538744088968658746405704546536264318813299639910580641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (71396625130959729532452670276041339381267199994922369968685381569793026786957475646653839728248881633152676444780473 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G026082F01AtanDown) * q11EdgeS004G026082F01AtanP6) = N3.frac (71396625130959729532452670276041339381267199994922369968685381569793026786957475646653839728248881633152676444780473) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (71396625130959729532452670276041339381267199994922369968685381569793026786957475646653839728248881633152676444780473 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (71396625130959729532452670276041339381267199994922369968685381569793026786957475646653839728248881633152676444780473 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G026082F01AtanDown) * q11EdgeS004G026082F01AtanP6) / (13 : Rat)) = N3.frac (71396625130959729532452670276041339381267199994922369968685381569793026786957475646653839728248881633152676444780473) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-6965008888894445321442091570484585299308471167703678160423017556553958446024900372117859042721814570760515887440219334619292589 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (71396625130959729532452670276041339381267199994922369968685381569793026786957475646653839728248881633152676444780473 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-6841395502199289671231695700310527969270204901045837634474528237982157191880289509479902055109050247146591955216302774229639955507998040755854016919297 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanH0) - (((-q11EdgeS004G026082F01AtanDown) * q11EdgeS004G026082F01AtanP6) / (13 : Rat))) = N3.frac (-6841395502199289671231695700310527969270204901045837634474528237982157191880289509479902055109050247146591955216302774229639955507998040755854016919297) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-6965008888894445321442091570484585299308471167703678160423017556553958446024900372117859042721814570760515887440219334619292589 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (71396625130959729532452670276041339381267199994922369968685381569793026786957475646653839728248881633152676444780473 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-6841395502199289671231695700310033190658047350120177737469515271500245010184324697456019065414771581470958339910071463120323190758280292708091688241407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanH0) + (((-q11EdgeS004G026082F01AtanDown) * q11EdgeS004G026082F01AtanP6) / (13 : Rat))) = N3.frac (-6841395502199289671231695700310033190658047350120177737469515271500245010184324697456019065414771581470958339910071463120323190758280292708091688241407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-3264986211 : Int) * 274877906944 - (-816246553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G026082F01AtanUp - q11EdgeS004G026082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6841395502199289671231695700310033190658047350120177737469515271500245010184324697456019065414771581470958339910071463120323190758280292708091688241407 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-6841395500103900849734376507683198571373876838122752131571259781875942544770443306539666460216161925189263632026260404832050551717252060364991068752127 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanH0) + (((-q11EdgeS004G026082F01AtanDown) * q11EdgeS004G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F01AtanUp - q11EdgeS004G026082F01AtanDown)) = N3.frac (-6841395500103900849734376507683198571373876838122752131571259781875942544770443306539666460216161925189263632026260404832050551717252060364991068752127) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G026082F01AtanSeries.lo = N3.frac (-6841395502199289671231695700310527969270204901045837634474528237982157191880289509479902055109050247146591955216302774229639955507998040755854016919297) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1b4b5e7d0da2e10
  have hBridge53 : q11EdgeS004G026082F01AtanSeries.hi = N3.frac (-6841395500103900849734376507683198571373876838122752131571259781875942544770443306539666460216161925189263632026260404832050551717252060364991068752127) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d41892963cb3387c
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6841395502199289671231695700310527969270204901045837634474528237982157191880289509479902055109050247146591955216302774229639955507998040755854016919297 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-6841395502199289671231695700310527969270204901045837634474528237982157191880289509479902055109050247146591955216302774229639955507998040755854016919297 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanH0) - (((-q11EdgeS004G026082F01AtanDown) * q11EdgeS004G026082F01AtanP6) / (13 : Rat))) = q11EdgeS004G026082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6841395500103900849734376507683198571373876838122752131571259781875942544770443306539666460216161925189263632026260404832050551717252060364991068752127 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-6841395500103900849734376507683198571373876838122752131571259781875942544770443306539666460216161925189263632026260404832050551717252060364991068752127 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G026082F01AtanDown * q11EdgeS004G026082F01AtanH0) + (((-q11EdgeS004G026082F01AtanDown) * q11EdgeS004G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F01AtanUp - q11EdgeS004G026082F01AtanDown)) = q11EdgeS004G026082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_636d18c495489772 : q11EdgeS004G026082F01AtanShifted.lo = N3.frac (53173639106727011818913258567894767634556009159452216976213296868069850129153501051669548078180967450340405578944816317460697259405409427175158368570190512672115434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a092b3c062c1d1b : q11EdgeS004G026082F01AtanShifted.hi = N3.frac (53173639106926843669547368822232424881346616814223836832286268782955516267533640933548573435831548427623380917793948702057714284184221998853075031449356065318296968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanShifted_exact : atanS q11EdgeS004G026082F01AtanReduced = q11EdgeS004G026082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082F01AtanReduced q11EdgeS004G026082F01AtanRatio q11EdgeS004G026082F01AtanIndex q11EdgeS004G026082F01AtanSeries q11EdgeS004G026082F01AtanShifted
    q11EdgeS004G026082F01AtanIndex_exact q11EdgeS004G026082F01AtanRatio_exact q11EdgeS004G026082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082F01AtanSeries.lo = N3.frac (-6841395502199289671231695700310527969270204901045837634474528237982157191880289509479902055109050247146591955216302774229639955507998040755854016919297) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1b4b5e7d0da2e10
  have hBridge9 : q11EdgeS004G026082F01AtanSeries.hi = N3.frac (-6841395500103900849734376507683198571373876838122752131571259781875942544770443306539666460216161925189263632026260404832050551717252060364991068752127) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d41892963cb3387c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-6841395502199289671231695700310527969270204901045837634474528237982157191880289509479902055109050247146591955216302774229639955507998040755854016919297 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (53173639106727011818913258567894767634556009159452216976213296868069850129153501051669548078180967450340405578944816317460697259405409427175158368570190512672115434191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G026082F01AtanSeries.lo) = N3.frac (53173639106727011818913258567894767634556009159452216976213296868069850129153501051669548078180967450340405578944816317460697259405409427175158368570190512672115434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-6841395500103900849734376507683198571373876838122752131571259781875942544770443306539666460216161925189263632026260404832050551717252060364991068752127 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (53173639106926843669547368822232424881346616814223836832286268782955516267533640933548573435831548427623380917793948702057714284184221998853075031449356065318296968497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G026082F01AtanSeries.hi) = N3.frac (53173639106926843669547368822232424881346616814223836832286268782955516267533640933548573435831548427623380917793948702057714284184221998853075031449356065318296968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082F01AtanShifted.lo = N3.frac (53173639106727011818913258567894767634556009159452216976213296868069850129153501051669548078180967450340405578944816317460697259405409427175158368570190512672115434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_636d18c495489772
  have hBridge21 : q11EdgeS004G026082F01AtanShifted.hi = N3.frac (53173639106926843669547368822232424881346616814223836832286268782955516267533640933548573435831548427623380917793948702057714284184221998853075031449356065318296968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a092b3c062c1d1b
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (53173639106727011818913258567894767634556009159452216976213296868069850129153501051669548078180967450340405578944816317460697259405409427175158368570190512672115434191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (53173639106727011818913258567894767634556009159452216976213296868069850129153501051669548078180967450340405578944816317460697259405409427175158368570190512672115434191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G026082F01AtanSeries.lo) = q11EdgeS004G026082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (53173639106926843669547368822232424881346616814223836832286268782955516267533640933548573435831548427623380917793948702057714284184221998853075031449356065318296968497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (53173639106926843669547368822232424881346616814223836832286268782955516267533640933548573435831548427623380917793948702057714284184221998853075031449356065318296968497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G026082F01AtanSeries.hi) = q11EdgeS004G026082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d87fc9c7f6afe2dd : q11EdgeS004G026082F01AtanPositive.lo = N3.frac (291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ff9c666db8353b4 : q11EdgeS004G026082F01AtanPositive.hi = N3.frac (291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F01AtanPositive_exact : atanP q11EdgeS004G026082F01AtanMagnitude = q11EdgeS004G026082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082F01AtanMagnitude q11EdgeS004G026082F01AtanReduced q11EdgeS004G026082F01AtanShifted q11EdgeS004G026082F01AtanPositive
    q11EdgeS004G026082F01AtanReduced_exact q11EdgeS004G026082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F01AtanMagnitude = N3.frac (20902509081738248511781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (20902509081738248511781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15742781990588248511780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082F01AtanShifted.lo = N3.frac (53173639106727011818913258567894767634556009159452216976213296868069850129153501051669548078180967450340405578944816317460697259405409427175158368570190512672115434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_636d18c495489772
  have hBridge24 : q11EdgeS004G026082F01AtanShifted.hi = N3.frac (53173639106926843669547368822232424881346616814223836832286268782955516267533640933548573435831548427623380917793948702057714284184221998853075031449356065318296968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a092b3c062c1d1b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (53173639106926843669547368822232424881346616814223836832286268782955516267533640933548573435831548427623380917793948702057714284184221998853075031449356065318296968497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F01AtanShifted.hi) = N3.frac (291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (53173639106727011818913258567894767634556009159452216976213296868069850129153501051669548078180967450340405578944816317460697259405409427175158368570190512672115434191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F01AtanShifted.lo) = N3.frac (291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082F01AtanPositive.lo = N3.frac (291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d87fc9c7f6afe2dd
  have hBridge46 : q11EdgeS004G026082F01AtanPositive.hi = N3.frac (291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ff9c666db8353b4
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F01AtanShifted.hi) = q11EdgeS004G026082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F01AtanShifted.lo) = q11EdgeS004G026082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082F01AtanValue_exact : atanI q11EdgeS004G026082F01AtanArgument = q11EdgeS004G026082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082F01AtanArgument q11EdgeS004G026082F01AtanMagnitude q11EdgeS004G026082F01AtanPositive q11EdgeS004G026082F01AtanValue
    q11EdgeS004G026082F01AtanMagnitude_exact q11EdgeS004G026082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F01AtanArgument = N3.frac (20902509081738248511781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (20902509081738248511781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20902509081738248511781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F01AtanPositive.lo = N3.frac (291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d87fc9c7f6afe2dd
  have hBridge10 : q11EdgeS004G026082F01AtanPositive.hi = N3.frac (291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ff9c666db8353b4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1461016914128 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29728156742792437185707047884393413736175960380440596503997499812573247627824396857301126114242547790741925134517569429136707213941104007220577377717645503177601056768 rfl
  have hInt13 : (291957713115940420630634625435119308220996358532995966469521705893424300773993118521187628740082014220176421296081301732970201185517844413820871766079729572958710964943 : Int) * 1099511627776 < ((1461016914128 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 189989286146244859787080525890658424142645294832596318324831758384809361708326138077572605780280883210655581291050807646371814761798803510938549150282354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G026082F01AtanPositive.lo) = N3.frac (1461016914128) 1099511627776 := root129_rdn_cert (1461016914128 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1461016914130 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29728158433865620157698930963069062271828984271095937626207461754737958151951119894524106724305064901675467183126821166185450601614709386334868922781535917718963748863 rfl
  have hInt17 : (291957713116140252482367322903902151952650904056642845514988784084375151486517404694053567144413347872133765294403051272574205742424498870876331038837594663195688131889 : Int) * 1099511627776 ≤ (1461016914130 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 189989284455171676815088642811982775606992270941940977202621796442644651184199415040349625170218366099722039242441555909323071374125198131824257605218464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G026082F01AtanPositive.hi) = N3.frac (1461016914130) 1099511627776 := root129_rup_cert (1461016914130 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082F01AtanValue.lo = N3.frac (91313557133) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G026082F01AtanValue.hi = N3.frac (730508457065) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461016914128 : Int) * 68719476736 = (91313557133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082F01AtanPositive.lo) = q11EdgeS004G026082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1461016914130 : Int) * 549755813888 = (730508457065 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082F01AtanPositive.hi) = q11EdgeS004G026082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082F01 : EV := ⟨⟨((288047842059 : Rat) / 137438953472), ((1152191368241 : Rat) / 549755813888)⟩, ⟨((1402020883965 : Rat) / 1099511627776), ((1402020883967 : Rat) / 1099511627776)⟩, ⟨((91313557133 : Rat) / 68719476736), ((730508457065 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G026082F01AtU_exact : edge q11EdgeS004G026082F01U q11EdgeS004G026082Y = q11EdgeS004G026082F01 := by
  refine q11Edge082_exact q11EdgeS004G026082F01U q11EdgeS004G026082Y q11EdgeS004G026082F01LogArgument q11EdgeS004G026082F01AtanArgument q11EdgeS004G026082F01LogValue q11EdgeS004G026082F01AtanValue q11EdgeS004G026082F01
    q11EdgeS004G026082F01LogArgument_exact q11EdgeS004G026082F01AtanArgument_exact q11EdgeS004G026082F01LogValue_exact q11EdgeS004G026082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F01U = N3.frac (20902509081738248511781) (6015342333485144845000) := rfl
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
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (20902509081738248511781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20902509081738248511781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082F01LogValue.lo = N3.frac (1402020883965) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G026082F01LogValue.hi = N3.frac (1402020883967) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1402020883965 : Int) * (1099511627776 : Int) = (1402020883965 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.lo) = N3.frac (1402020883965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1402020883967 : Int) * (1099511627776 : Int) = (1402020883967 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.hi) = N3.frac (1402020883967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082F01AtanValue.lo = N3.frac (91313557133) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G026082F01AtanValue.hi = N3.frac (730508457065) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1402020883965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (302509256189 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.lo) - (1 : Rat)) = N3.frac (302509256189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20902509081738248511781 : Int) * (302509256189 : Int) * (6613938840720133839641085214720000 : Int) = (6323202474800454960490506513662609 : Int) * 6015342333485144845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.lo) - (1 : Rat))) = N3.frac (6323202474800454960490506513662609) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (645892464914075570277449728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (91313557133 : Int) * (645892464914075570277449728 : Int) = (736176616450645974488984375 : Int) * 1203068466697028969 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082F01AtanValue.lo) = N3.frac (736176616450645974488984375) (645892464914075570277449728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (645892464914075570277449728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6323202474800454960490506513662609 : Int) * 645892464914075570277449728 + (736176616450645974488984375 : Int) * 6613938840720133839641085214720000) * (6613938840720133839641085214720000 : Int) = (13861651027255069739257706513662609 : Int) * 6613938840720133839641085214720000 * 645892464914075570277449728 := rfl
  have hBridge57 : ((q11EdgeS004G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F01AtanValue.lo)) = N3.frac (13861651027255069739257706513662609) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1402020883967 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (302509256191 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.hi) - (1 : Rat)) = N3.frac (302509256191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20902509081738248511781 : Int) * (302509256191 : Int) * (6613938840720133839641085214720000 : Int) = (6323202474842259978653983010686171 : Int) * 6015342333485144845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.hi) - (1 : Rat))) = N3.frac (6323202474842259978653983010686171) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (730508457065 : Int) * (5167139719312604562219597824 : Int) = (5889412931613229869491796875 : Int) * 1203068466697028969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082F01AtanValue.hi) = N3.frac (5889412931613229869491796875) (5167139719312604562219597824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6323202474842259978653983010686171 : Int) * 5167139719312604562219597824 + (5889412931613229869491796875 : Int) * 6613938840720133839641085214720000) * (6613938840720133839641085214720000 : Int) = (13861651027307194211603483010686171 : Int) * 6613938840720133839641085214720000 * 5167139719312604562219597824 := rfl
  have hBridge77 : ((q11EdgeS004G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F01AtanValue.hi)) = N3.frac (13861651027307194211603483010686171) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6613938840720133839641085214720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2304382736472 : Int) * 6613938840720133839641085214720000 ≤ (13861651027255069739257706513662609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2974909661428401373439909989187584 rfl
  have hInt80 : (13861651027255069739257706513662609 : Int) * 1099511627776 < ((2304382736472 : Int)+1) * 6613938840720133839641085214720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3639029179291732466201175225532415 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F01AtanValue.lo))) = N3.frac (2304382736472) 1099511627776 := root129_rdn_cert (2304382736472 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6613938840720133839641085214720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2304382736482 : Int)-1) * 6613938840720133839641085214720000 < (13861651027307194211603483010686171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 760923530817010177730016702365695 rfl
  have hInt84 : (13861651027307194211603483010686171 : Int) * 1099511627776 ≤ (2304382736482 : Int) * 6613938840720133839641085214720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5853015309903123661911068512354304 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F01AtanValue.hi))) = N3.frac (2304382736482) 1099511627776 := root129_rup_cert (2304382736482 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082F01.g.lo = N3.frac (288047842059) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2304382736472 : Int) * 137438953472 = (288047842059 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F01AtanValue.lo))) = q11EdgeS004G026082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082F01.g.hi = N3.frac (1152191368241) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2304382736482 : Int) * 549755813888 = (1152191368241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F01AtanValue.hi))) = q11EdgeS004G026082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082F01.l.lo = N3.frac (1402020883965) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1402020883965 : Int) * 1099511627776 = (1402020883965 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.lo) = q11EdgeS004G026082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082F01.l.hi = N3.frac (1402020883967) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1402020883967 : Int) * 1099511627776 = (1402020883967 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F01LogValue.hi) = q11EdgeS004G026082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082F01.a.lo = N3.frac (91313557133) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (91313557133 : Int) * 68719476736 = (91313557133 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G026082F01AtanValue.lo = q11EdgeS004G026082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082F01.a.hi = N3.frac (730508457065) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (730508457065 : Int) * 549755813888 = (730508457065 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G026082F01AtanValue.hi = q11EdgeS004G026082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082F01_exact : edge (q11EdgeS004G026082X + frequencyEdge 1) q11EdgeS004G026082Y = q11EdgeS004G026082F01 := by
  rw [q11EdgeS004G026082F01U_exact]
  exact q11EdgeS004G026082F01AtU_exact

end Li2Lean.P0.Q11Data
end
