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
def q11EdgeS004G026082E0U : Rat := ((11879495581510531244281 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082E0LogArgument : Rat := ((167745198926275475290380284195909106095206961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082E0AtanArgument : Rat := ((11879495581510531244281 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082E0U_exact : q11EdgeS004G026082X = q11EdgeS004G026082E0U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082E0U = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11879495581510531244281 : Int) * 6015342333485144845000 = (11879495581510531244281 : Int) * 6015342333485144845000 := rfl
  have hBridge6 : q11EdgeS004G026082X = q11EdgeS004G026082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G026082E0LogArgument_exact : q11EdgeS004G026082E0U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082E0LogArgument := by
  have hBridge1 : q11EdgeS004G026082E0U = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11879495581510531244281 : Int) * (11879495581510531244281 : Int) * (36184343389018507536765812290630074025000000 : Int) = (141122415271128234882057784195909106095206961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082E0U * q11EdgeS004G026082E0U) = N3.frac (141122415271128234882057784195909106095206961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0U ^ 2) = (q11EdgeS004G026082E0U * q11EdgeS004G026082E0U) := pow_two q11EdgeS004G026082E0U
  have hBridge8 : (q11EdgeS004G026082E0U ^ 2) = N3.frac (141122415271128234882057784195909106095206961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((141122415271128234882057784195909106095206961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (167745198926275475290380284195909106095206961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082E0U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (167745198926275475290380284195909106095206961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082E0LogArgument = N3.frac (167745198926275475290380284195909106095206961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167745198926275475290380284195909106095206961 : Int) * 36184343389018507536765812290630074025000000 = (167745198926275475290380284195909106095206961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082E0U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082E0AtanArgument_exact : q11EdgeS004G026082E0U / q11EdgeS004G026082Y = q11EdgeS004G026082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G026082E0U = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11879495581510531244281 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (11879495581510531244281 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082E0U / q11EdgeS004G026082Y) = N3.frac (11879495581510531244281) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082E0AtanArgument = N3.frac (11879495581510531244281) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11879495581510531244281 : Int) * 5159727091150000000000 = (11879495581510531244281 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082E0U / q11EdgeS004G026082Y) = q11EdgeS004G026082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082E0LogK : Int := 2
def q11EdgeS004G026082E0LogDown : Rat := ((637146412815 : Rat) / 549755813888)
def q11EdgeS004G026082E0LogUp : Rat := ((1274292825631 : Rat) / 1099511627776)
def q11EdgeS004G026082E0LogY : Rat := ((87390598927 : Rat) / 1186902226703)
theorem q11EdgeS004G026082E0LogK_exact : logRed q11EdgeS004G026082E0LogArgument = q11EdgeS004G026082E0LogK := by
  have hBridge1 : q11EdgeS004G026082E0LogArgument = N3.frac (167745198926275475290380284195909106095206961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16591781011677695683707927153065075097658641 : Int) * 167745198926275475290380284195909106095206961 + (-76917012875511755571607667652583297948693817 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082E0LogArgument.num = (167745198926275475290380284195909106095206961 : Int) ∧ q11EdgeS004G026082E0LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (16591781011677695683707927153065075097658641) (-76917012875511755571607667652583297948693817) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 167745198926275475290380284195909106095206961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (167745198926275475290380284195909106095206961 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 167745198926275475290380284195909106095206961 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (167745198926275475290380284195909106095206961 : Int) * 1 * (144737373556074030147063249162520296100000000 : Int) = (167745198926275475290380284195909106095206961 : Int) * 36184343389018507536765812290630074025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082E0LogArgument / pow2z (2 : Int)) = N3.frac (167745198926275475290380284195909106095206961) (144737373556074030147063249162520296100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (167745198926275475290380284195909106095206961 : Int) * 3 ≤ (4 : Int) * 144737373556074030147063249162520296100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75713897445469694717112144062353866114379117 rfl
  have hBridge42 : (q11EdgeS004G026082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (144737373556074030147063249162520296100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144737373556074030147063249162520296099999999 rfl
  have hInt45 : (2 : Int) * 144737373556074030147063249162520296100000000 ≤ (167745198926275475290380284195909106095206961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213760849666678365577014354262686726085620883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G026082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 167745198926275475290380284195909106095206961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G026082E0LogDown_exact : rdn (q11EdgeS004G026082E0LogArgument / pow2z q11EdgeS004G026082E0LogK) = q11EdgeS004G026082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G026082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E0LogArgument = N3.frac (167745198926275475290380284195909106095206961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (144737373556074030147063249162520296100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167745198926275475290380284195909106095206961 : Int) * 1 * (144737373556074030147063249162520296100000000 : Int) = (167745198926275475290380284195909106095206961 : Int) * 36184343389018507536765812290630074025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E0LogArgument / pow2z q11EdgeS004G026082E0LogK) = N3.frac (167745198926275475290380284195909106095206961) (144737373556074030147063249162520296100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (144737373556074030147063249162520296100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274292825630 : Int) * 144737373556074030147063249162520296100000000 ≤ (167745198926275475290380284195909106095206961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3658127951060328664789313388819877716148736 rfl
  have hInt18 : (167745198926275475290380284195909106095206961 : Int) * 1099511627776 < ((1274292825630 : Int)+1) * 144737373556074030147063249162520296100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141079245605013701482273935773700418383851263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082E0LogArgument / pow2z q11EdgeS004G026082E0LogK)) = N3.frac (1274292825630) 1099511627776 := root129_rdn_cert (1274292825630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082E0LogDown = N3.frac (637146412815) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274292825630 : Int) * 549755813888 = (637146412815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082E0LogArgument / pow2z q11EdgeS004G026082E0LogK)) = q11EdgeS004G026082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082E0LogUp_exact : rup (q11EdgeS004G026082E0LogArgument / pow2z q11EdgeS004G026082E0LogK) = q11EdgeS004G026082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G026082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E0LogArgument = N3.frac (167745198926275475290380284195909106095206961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (144737373556074030147063249162520296100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167745198926275475290380284195909106095206961 : Int) * 1 * (144737373556074030147063249162520296100000000 : Int) = (167745198926275475290380284195909106095206961 : Int) * 36184343389018507536765812290630074025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E0LogArgument / pow2z q11EdgeS004G026082E0LogK) = N3.frac (167745198926275475290380284195909106095206961) (144737373556074030147063249162520296100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (144737373556074030147063249162520296100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274292825631 : Int)-1) * 144737373556074030147063249162520296100000000 < (167745198926275475290380284195909106095206961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3658127951060328664789313388819877716148735 rfl
  have hInt18 : (167745198926275475290380284195909106095206961 : Int) * 1099511627776 ≤ (1274292825631 : Int) * 144737373556074030147063249162520296100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141079245605013701482273935773700418383851264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082E0LogArgument / pow2z q11EdgeS004G026082E0LogK)) = N3.frac (1274292825631) 1099511627776 := root129_rup_cert (1274292825631 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082E0LogUp = N3.frac (1274292825631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274292825631 : Int) * 1099511627776 = (1274292825631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082E0LogArgument / pow2z q11EdgeS004G026082E0LogK)) = q11EdgeS004G026082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082E0LogY_exact : logCoordinate q11EdgeS004G026082E0LogDown = q11EdgeS004G026082E0LogY := by
  have hBridge1 : q11EdgeS004G026082E0LogDown = N3.frac (637146412815) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((637146412815 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (87390598927 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082E0LogDown - (1 : Rat)) = N3.frac (87390598927) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((637146412815 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1186902226703 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082E0LogDown + (1 : Rat)) = N3.frac (1186902226703) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87390598927 : Int) * 549755813888 * (1186902226703 : Int) = (87390598927 : Int) * 549755813888 * (1186902226703 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082E0LogDown - (1 : Rat)) / (q11EdgeS004G026082E0LogDown + (1 : Rat))) = N3.frac (87390598927) (1186902226703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082E0LogDown = ((q11EdgeS004G026082E0LogDown - (1 : Rat)) / (q11EdgeS004G026082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082E0LogDown = N3.frac (87390598927) (1186902226703) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt23 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87390598927 : Int) * 1186902226703 = (87390598927 : Int) * 1186902226703 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082E0LogDown = q11EdgeS004G026082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082E0LogH0 : Rat := ((19259248698948327570958830413605982962956660966738942106961388882853545848730023170037005275466858005307771877564028164024812 : Rat) / 19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785)
def q11EdgeS004G026082E0LogH1 : Rat := ((4563703026257670441233425954599792481400502316622753654154517423903629370733875522594178878474929763 : Rat) / 13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865)
def q11EdgeS004G026082E0LogH2 : Rat := ((1944950163972481566737685711937383222396040718896748677203807769809406272352 : Rat) / 9687080451511637584817895441102833587660646186003957531936071064321101874985)
def q11EdgeS004G026082E0LogH3 : Rat := ((197301518004163266012602362036556760519570637585199 : Rat) / 1375285971527969637984447529658649413228213392770933)
def q11EdgeS004G026082E0LogH4 : Rat := ((15564839904305313630714260 : Rat) / 139464952679501421018770691)
def q11EdgeS004G026082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082E0LogP1 : Rat := ((7637116780819773551329 : Rat) / 1408736895752539606250209)
def q11EdgeS004G026082E0LogP2 : Rat := ((58325552723878981089981823076698560597666241 : Rat) / 1984539641454501642113199898497329600617912543681)
def q11EdgeS004G026082E0LogP3 : Rat := ((445439057458124618661283972582598238549926622150595343134023984289 : Rat) / 2795694214000472607451052075354353127751990241270983414700164809327879329)
def q11EdgeS004G026082E0LogP4 : Rat := ((3401870100545986830542282265699825571591073099597124640351467019228566447830855631070081 : Rat) / 3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761)
def q11EdgeS004G026082E0LogP5 : Rat := ((25980479231048806318678006316825067971716758041458873158390428455745041487162041988706760090446197733849687649 : Rat) / 5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049)
def q11EdgeS004G026082E0LogP6 : Rat := ((198415953909182445459812036536359687074227799340851557546384498015912219992089395423530234708950528831716108302419560618698118835521 : Rat) / 7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241)
theorem q11EdgeS004G026082E0LogH6_exact : hsum (q11EdgeS004G026082E0LogY ^ 2) 6 0 = q11EdgeS004G026082E0LogH6 := by
  have hBridge1 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt2 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge6 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge8 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082E0LogH5_exact : hsum (q11EdgeS004G026082E0LogY ^ 2) 5 1 = q11EdgeS004G026082E0LogH5 := by
  have hBridge1 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt2 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge6 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge8 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7637116780819773551329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1408736895752539606250209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH6)) = q11EdgeS004G026082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 5 0 q11EdgeS004G026082E0LogH6 q11EdgeS004G026082E0LogH5 q11EdgeS004G026082E0LogH6_exact hBridge32
theorem q11EdgeS004G026082E0LogH4_exact : hsum (q11EdgeS004G026082E0LogY ^ 2) 4 2 = q11EdgeS004G026082E0LogH4 := by
  have hBridge1 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt2 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge6 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge8 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E0LogH4 = N3.frac (15564839904305313630714260) (139464952679501421018770691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15496105853277935668752299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7637116780819773551329 : Int) * (1 : Int) * (15496105853277935668752299 : Int) = (7637116780819773551329 : Int) * 1408736895752539606250209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH5) = N3.frac (7637116780819773551329) (15496105853277935668752299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15496105853277935668752299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139464952679501421018770691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15496105853277935668752299 + (7637116780819773551329 : Int) * 9) * (139464952679501421018770691 : Int) = (15564839904305313630714260 : Int) * 9 * 15496105853277935668752299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH5)) = N3.frac (15564839904305313630714260) (139464952679501421018770691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139464952679501421018770691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139464952679501421018770691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15564839904305313630714260 : Int) * 139464952679501421018770691 = (15564839904305313630714260 : Int) * 139464952679501421018770691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH5)) = q11EdgeS004G026082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 4 1 q11EdgeS004G026082E0LogH5 q11EdgeS004G026082E0LogH4 q11EdgeS004G026082E0LogH5_exact hBridge32
theorem q11EdgeS004G026082E0LogH3_exact : hsum (q11EdgeS004G026082E0LogY ^ 2) 3 3 = q11EdgeS004G026082E0LogH3 := by
  have hBridge1 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt2 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge6 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge8 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E0LogH3 = N3.frac (197301518004163266012602362036556760519570637585199) (1375285971527969637984447529658649413228213392770933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E0LogH4 = N3.frac (15564839904305313630714260) (139464952679501421018770691) := rfl
  have hInt19 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139464952679501421018770691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196469424503995662569206789951235630461173341824419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7637116780819773551329 : Int) * (15564839904305313630714260 : Int) * (196469424503995662569206789951235630461173341824419 : Int) = (118870500023943349056510297903018579771042251540 : Int) * 1408736895752539606250209 * 139464952679501421018770691 := rfl
  have hBridge23 : ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH4) = N3.frac (118870500023943349056510297903018579771042251540) (196469424503995662569206789951235630461173341824419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196469424503995662569206789951235630461173341824419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1375285971527969637984447529658649413228213392770933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 196469424503995662569206789951235630461173341824419 + (118870500023943349056510297903018579771042251540 : Int) * 7) * (1375285971527969637984447529658649413228213392770933 : Int) = (197301518004163266012602362036556760519570637585199 : Int) * 7 * 196469424503995662569206789951235630461173341824419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH4)) = N3.frac (197301518004163266012602362036556760519570637585199) (1375285971527969637984447529658649413228213392770933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1375285971527969637984447529658649413228213392770933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1375285971527969637984447529658649413228213392770933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197301518004163266012602362036556760519570637585199 : Int) * 1375285971527969637984447529658649413228213392770933 = (197301518004163266012602362036556760519570637585199 : Int) * 1375285971527969637984447529658649413228213392770933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH4)) = q11EdgeS004G026082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 3 2 q11EdgeS004G026082E0LogH4 q11EdgeS004G026082E0LogH3 q11EdgeS004G026082E0LogH4_exact hBridge32
theorem q11EdgeS004G026082E0LogH2_exact : hsum (q11EdgeS004G026082E0LogY ^ 2) 2 4 = q11EdgeS004G026082E0LogH2 := by
  have hBridge1 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt2 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge6 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge8 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E0LogH2 = N3.frac (1944950163972481566737685711937383222396040718896748677203807769809406272352) (9687080451511637584817895441102833587660646186003957531936071064321101874985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E0LogH3 = N3.frac (197301518004163266012602362036556760519570637585199) (1375285971527969637984447529658649413228213392770933) := rfl
  have hInt19 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1375285971527969637984447529658649413228213392770933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1937416090302327516963579088220566717532129237200791506387214212864220374997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7637116780819773551329 : Int) * (197301518004163266012602362036556760519570637585199 : Int) * (1937416090302327516963579088220566717532129237200791506387214212864220374997 : Int) = (1506814734030809954821324743363300972782296339191434163318711389037179471 : Int) * 1408736895752539606250209 * 1375285971527969637984447529658649413228213392770933 := rfl
  have hBridge23 : ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH3) = N3.frac (1506814734030809954821324743363300972782296339191434163318711389037179471) (1937416090302327516963579088220566717532129237200791506387214212864220374997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1937416090302327516963579088220566717532129237200791506387214212864220374997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9687080451511637584817895441102833587660646186003957531936071064321101874985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1937416090302327516963579088220566717532129237200791506387214212864220374997 + (1506814734030809954821324743363300972782296339191434163318711389037179471 : Int) * 5) * (9687080451511637584817895441102833587660646186003957531936071064321101874985 : Int) = (1944950163972481566737685711937383222396040718896748677203807769809406272352 : Int) * 5 * 1937416090302327516963579088220566717532129237200791506387214212864220374997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH3)) = N3.frac (1944950163972481566737685711937383222396040718896748677203807769809406272352) (9687080451511637584817895441102833587660646186003957531936071064321101874985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9687080451511637584817895441102833587660646186003957531936071064321101874985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9687080451511637584817895441102833587660646186003957531936071064321101874985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1944950163972481566737685711937383222396040718896748677203807769809406272352 : Int) * 9687080451511637584817895441102833587660646186003957531936071064321101874985 = (1944950163972481566737685711937383222396040718896748677203807769809406272352 : Int) * 9687080451511637584817895441102833587660646186003957531936071064321101874985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH3)) = q11EdgeS004G026082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 2 3 q11EdgeS004G026082E0LogH3 q11EdgeS004G026082E0LogH2 q11EdgeS004G026082E0LogH3_exact hBridge32
theorem q11EdgeS004G026082E0LogH1_exact : hsum (q11EdgeS004G026082E0LogY ^ 2) 1 5 = q11EdgeS004G026082E0LogH1 := by
  have hBridge1 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt2 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge6 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge8 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E0LogH1 = N3.frac (4563703026257670441233425954599792481400502316622753654154517423903629370733875522594178878474929763) (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E0LogH2 = N3.frac (1944950163972481566737685711937383222396040718896748677203807769809406272352) (9687080451511637584817895441102833587660646186003957531936071064321101874985) := rfl
  have hInt19 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9687080451511637584817895441102833587660646186003957531936071064321101874985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7637116780819773551329 : Int) * (1944950163972481566737685711937383222396040718896748677203807769809406272352 : Int) * (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 : Int) = (14853811535132409134650711493196778254104844712948446518754881660688742605394809595914966825555808 : Int) * 1408736895752539606250209 * 9687080451511637584817895441102833587660646186003957531936071064321101874985 := rfl
  have hBridge23 : ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH2) = N3.frac (14853811535132409134650711493196778254104844712948446518754881660688742605394809595914966825555808) (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 + (14853811535132409134650711493196778254104844712948446518754881660688742605394809595914966825555808 : Int) * 3) * (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 : Int) = (4563703026257670441233425954599792481400502316622753654154517423903629370733875522594178878474929763 : Int) * 3 * 13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH2)) = N3.frac (4563703026257670441233425954599792481400502316622753654154517423903629370733875522594178878474929763) (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4563703026257670441233425954599792481400502316622753654154517423903629370733875522594178878474929763 : Int) * 13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 = (4563703026257670441233425954599792481400502316622753654154517423903629370733875522594178878474929763 : Int) * 13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH2)) = q11EdgeS004G026082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 1 4 q11EdgeS004G026082E0LogH2 q11EdgeS004G026082E0LogH1 q11EdgeS004G026082E0LogH2_exact hBridge32
theorem q11EdgeS004G026082E0LogH0_exact : hsum (q11EdgeS004G026082E0LogY ^ 2) 0 6 = q11EdgeS004G026082E0LogH0 := by
  have hBridge1 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt2 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge6 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge8 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082E0LogH0 = N3.frac (19259248698948327570958830413605982962956660966738942106961388882853545848730023170037005275466858005307771877564028164024812) (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082E0LogH1 = N3.frac (4563703026257670441233425954599792481400502316622753654154517423903629370733875522594178878474929763) (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865) := rfl
  have hInt19 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7637116780819773551329 : Int) * (4563703026257670441233425954599792481400502316622753654154517423903629370733875522594178878474929763 : Int) * (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 : Int) = (34853532964510438567499956288998029334085247948112627825612108083530141573634208431533971319242922700398798627308350305027 : Int) * 1408736895752539606250209 * 13646547644167614096296325729319787109439192415729415622907287626728821884385442138994791734948121865 := rfl
  have hBridge23 : ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH1) = N3.frac (34853532964510438567499956288998029334085247948112627825612108083530141573634208431533971319242922700398798627308350305027) (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 + (34853532964510438567499956288998029334085247948112627825612108083530141573634208431533971319242922700398798627308350305027 : Int) * 1) * (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 : Int) = (19259248698948327570958830413605982962956660966738942106961388882853545848730023170037005275466858005307771877564028164024812 : Int) * 1 * 19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH1)) = N3.frac (19259248698948327570958830413605982962956660966738942106961388882853545848730023170037005275466858005307771877564028164024812) (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19259248698948327570958830413605982962956660966738942106961388882853545848730023170037005275466858005307771877564028164024812 : Int) * 19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 = (19259248698948327570958830413605982962956660966738942106961388882853545848730023170037005275466858005307771877564028164024812 : Int) * 19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082E0LogY ^ 2) * q11EdgeS004G026082E0LogH1)) = q11EdgeS004G026082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 0 5 q11EdgeS004G026082E0LogH1 q11EdgeS004G026082E0LogH0 q11EdgeS004G026082E0LogH1_exact hBridge32
theorem q11EdgeS004G026082E0LogP0_exact : (q11EdgeS004G026082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082E0LogP0 := by
  have hBridge1 : q11EdgeS004G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082E0LogP1_exact : (q11EdgeS004G026082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082E0LogP1 := by
  have hBridge1 : q11EdgeS004G026082E0LogP1 = N3.frac (7637116780819773551329) (1408736895752539606250209) := rfl
  have hBridge2 : q11EdgeS004G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt4 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge8 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge10 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7637116780819773551329 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1 * 1408736895752539606250209 := rfl
  have hBridge15 : (q11EdgeS004G026082E0LogP0 * (q11EdgeS004G026082E0LogY ^ 2)) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7637116780819773551329 : Int) * 1408736895752539606250209 = (7637116780819773551329 : Int) * 1408736895752539606250209 := rfl
  have hBridge19 : (q11EdgeS004G026082E0LogP0 * (q11EdgeS004G026082E0LogY ^ 2)) = q11EdgeS004G026082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 0 q11EdgeS004G026082E0LogP0 q11EdgeS004G026082E0LogP1 q11EdgeS004G026082E0LogP0_exact hBridge19
theorem q11EdgeS004G026082E0LogP2_exact : (q11EdgeS004G026082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082E0LogP2 := by
  have hBridge1 : q11EdgeS004G026082E0LogP2 = N3.frac (58325552723878981089981823076698560597666241) (1984539641454501642113199898497329600617912543681) := rfl
  have hBridge2 : q11EdgeS004G026082E0LogP1 = N3.frac (7637116780819773551329) (1408736895752539606250209) := rfl
  have hBridge3 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt4 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge8 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge10 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge9.trans hBridge8
  have hInt11 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1984539641454501642113199898497329600617912543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7637116780819773551329 : Int) * (7637116780819773551329 : Int) * (1984539641454501642113199898497329600617912543681 : Int) = (58325552723878981089981823076698560597666241 : Int) * 1408736895752539606250209 * 1408736895752539606250209 := rfl
  have hBridge15 : (q11EdgeS004G026082E0LogP1 * (q11EdgeS004G026082E0LogY ^ 2)) = N3.frac (58325552723878981089981823076698560597666241) (1984539641454501642113199898497329600617912543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1984539641454501642113199898497329600617912543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1984539641454501642113199898497329600617912543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58325552723878981089981823076698560597666241 : Int) * 1984539641454501642113199898497329600617912543681 = (58325552723878981089981823076698560597666241 : Int) * 1984539641454501642113199898497329600617912543681 := rfl
  have hBridge19 : (q11EdgeS004G026082E0LogP1 * (q11EdgeS004G026082E0LogY ^ 2)) = q11EdgeS004G026082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 1 q11EdgeS004G026082E0LogP1 q11EdgeS004G026082E0LogP2 q11EdgeS004G026082E0LogP1_exact hBridge19
theorem q11EdgeS004G026082E0LogP3_exact : (q11EdgeS004G026082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082E0LogP3 := by
  have hBridge1 : q11EdgeS004G026082E0LogP3 = N3.frac (445439057458124618661283972582598238549926622150595343134023984289) (2795694214000472607451052075354353127751990241270983414700164809327879329) := rfl
  have hBridge2 : q11EdgeS004G026082E0LogP2 = N3.frac (58325552723878981089981823076698560597666241) (1984539641454501642113199898497329600617912543681) := rfl
  have hBridge3 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt4 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge8 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge10 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge9.trans hBridge8
  have hInt11 : (1984539641454501642113199898497329600617912543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2795694214000472607451052075354353127751990241270983414700164809327879329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58325552723878981089981823076698560597666241 : Int) * (7637116780819773551329 : Int) * (2795694214000472607451052075354353127751990241270983414700164809327879329 : Int) = (445439057458124618661283972582598238549926622150595343134023984289 : Int) * 1984539641454501642113199898497329600617912543681 * 1408736895752539606250209 := rfl
  have hBridge15 : (q11EdgeS004G026082E0LogP2 * (q11EdgeS004G026082E0LogY ^ 2)) = N3.frac (445439057458124618661283972582598238549926622150595343134023984289) (2795694214000472607451052075354353127751990241270983414700164809327879329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2795694214000472607451052075354353127751990241270983414700164809327879329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2795694214000472607451052075354353127751990241270983414700164809327879329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (445439057458124618661283972582598238549926622150595343134023984289 : Int) * 2795694214000472607451052075354353127751990241270983414700164809327879329 = (445439057458124618661283972582598238549926622150595343134023984289 : Int) * 2795694214000472607451052075354353127751990241270983414700164809327879329 := rfl
  have hBridge19 : (q11EdgeS004G026082E0LogP2 * (q11EdgeS004G026082E0LogY ^ 2)) = q11EdgeS004G026082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 2 q11EdgeS004G026082E0LogP2 q11EdgeS004G026082E0LogP3 q11EdgeS004G026082E0LogP2_exact hBridge19
theorem q11EdgeS004G026082E0LogP4_exact : (q11EdgeS004G026082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082E0LogP4 := by
  have hBridge1 : q11EdgeS004G026082E0LogP4 = N3.frac (3401870100545986830542282265699825571591073099597124640351467019228566447830855631070081) (3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761) := rfl
  have hBridge2 : q11EdgeS004G026082E0LogP3 = N3.frac (445439057458124618661283972582598238549926622150595343134023984289) (2795694214000472607451052075354353127751990241270983414700164809327879329) := rfl
  have hBridge3 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt4 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge8 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge10 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge9.trans hBridge8
  have hInt11 : (2795694214000472607451052075354353127751990241270983414700164809327879329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (445439057458124618661283972582598238549926622150595343134023984289 : Int) * (7637116780819773551329 : Int) * (3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761 : Int) = (3401870100545986830542282265699825571591073099597124640351467019228566447830855631070081 : Int) * 2795694214000472607451052075354353127751990241270983414700164809327879329 * 1408736895752539606250209 := rfl
  have hBridge15 : (q11EdgeS004G026082E0LogP3 * (q11EdgeS004G026082E0LogY ^ 2)) = N3.frac (3401870100545986830542282265699825571591073099597124640351467019228566447830855631070081) (3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3401870100545986830542282265699825571591073099597124640351467019228566447830855631070081 : Int) * 3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761 = (3401870100545986830542282265699825571591073099597124640351467019228566447830855631070081 : Int) * 3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761 := rfl
  have hBridge19 : (q11EdgeS004G026082E0LogP3 * (q11EdgeS004G026082E0LogY ^ 2)) = q11EdgeS004G026082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 3 q11EdgeS004G026082E0LogP3 q11EdgeS004G026082E0LogP4 q11EdgeS004G026082E0LogP3_exact hBridge19
theorem q11EdgeS004G026082E0LogP5_exact : (q11EdgeS004G026082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082E0LogP5 := by
  have hBridge1 : q11EdgeS004G026082E0LogP5 = N3.frac (25980479231048806318678006316825067971716758041458873158390428455745041487162041988706760090446197733849687649) (5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049) := rfl
  have hBridge2 : q11EdgeS004G026082E0LogP4 = N3.frac (3401870100545986830542282265699825571591073099597124640351467019228566447830855631070081) (3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761) := rfl
  have hBridge3 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt4 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge8 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge10 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge9.trans hBridge8
  have hInt11 : (3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3401870100545986830542282265699825571591073099597124640351467019228566447830855631070081 : Int) * (7637116780819773551329 : Int) * (5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049 : Int) = (25980479231048806318678006316825067971716758041458873158390428455745041487162041988706760090446197733849687649 : Int) * 3938397588504361932553052158533849093633244564424073772844816053889991885825524426838323733029761 * 1408736895752539606250209 := rfl
  have hBridge15 : (q11EdgeS004G026082E0LogP4 * (q11EdgeS004G026082E0LogY ^ 2)) = N3.frac (25980479231048806318678006316825067971716758041458873158390428455745041487162041988706760090446197733849687649) (5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25980479231048806318678006316825067971716758041458873158390428455745041487162041988706760090446197733849687649 : Int) * 5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049 = (25980479231048806318678006316825067971716758041458873158390428455745041487162041988706760090446197733849687649 : Int) * 5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049 := rfl
  have hBridge19 : (q11EdgeS004G026082E0LogP4 * (q11EdgeS004G026082E0LogY ^ 2)) = q11EdgeS004G026082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 4 q11EdgeS004G026082E0LogP4 q11EdgeS004G026082E0LogP5 q11EdgeS004G026082E0LogP4_exact hBridge19
theorem q11EdgeS004G026082E0LogP6_exact : (q11EdgeS004G026082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082E0LogP6 := by
  have hBridge1 : q11EdgeS004G026082E0LogP6 = N3.frac (198415953909182445459812036536359687074227799340851557546384498015912219992089395423530234708950528831716108302419560618698118835521) (7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241) := rfl
  have hBridge2 : q11EdgeS004G026082E0LogP5 = N3.frac (25980479231048806318678006316825067971716758041458873158390428455745041487162041988706760090446197733849687649) (5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049) := rfl
  have hBridge3 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hInt4 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge8 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge10 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge9.trans hBridge8
  have hInt11 : (5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25980479231048806318678006316825067971716758041458873158390428455745041487162041988706760090446197733849687649 : Int) * (7637116780819773551329 : Int) * (7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241 : Int) = (198415953909182445459812036536359687074227799340851557546384498015912219992089395423530234708950528831716108302419560618698118835521 : Int) * 5548165993068922693330831300812982664826140178583211970890556067754694287779621633940972959349961062801550672131809470049 * 1408736895752539606250209 := rfl
  have hBridge15 : (q11EdgeS004G026082E0LogP5 * (q11EdgeS004G026082E0LogY ^ 2)) = N3.frac (198415953909182445459812036536359687074227799340851557546384498015912219992089395423530234708950528831716108302419560618698118835521) (7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198415953909182445459812036536359687074227799340851557546384498015912219992089395423530234708950528831716108302419560618698118835521 : Int) * 7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241 = (198415953909182445459812036536359687074227799340851557546384498015912219992089395423530234708950528831716108302419560618698118835521 : Int) * 7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241 := rfl
  have hBridge19 : (q11EdgeS004G026082E0LogP5 * (q11EdgeS004G026082E0LogY ^ 2)) = q11EdgeS004G026082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0LogY ^ 2) 5 q11EdgeS004G026082E0LogP5 q11EdgeS004G026082E0LogP6 q11EdgeS004G026082E0LogP5_exact hBridge19
def q11EdgeS004G026082E0LogPositive : QI := ⟨((105403282575 : Rat) / 68719476736), ((1686452521201 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082E0LogPositive_exact : logPos q11EdgeS004G026082E0LogArgument q11EdgeS004G026082E0LogK = q11EdgeS004G026082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082E0LogArgument q11EdgeS004G026082E0LogK q11EdgeS004G026082E0LogDown q11EdgeS004G026082E0LogUp q11EdgeS004G026082E0LogY q11EdgeS004G026082E0LogH0 q11EdgeS004G026082E0LogP6 q11EdgeS004G026082E0LogPositive
    q11EdgeS004G026082E0LogDown_exact q11EdgeS004G026082E0LogUp_exact q11EdgeS004G026082E0LogY_exact q11EdgeS004G026082E0LogH0_exact q11EdgeS004G026082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E0LogDown = N3.frac (637146412815) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G026082E0LogUp = N3.frac (1274292825631) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082E0LogY = N3.frac (87390598927) (1186902226703) := rfl
  have hBridge7 : q11EdgeS004G026082E0LogH0 = N3.frac (19259248698948327570958830413605982962956660966738942106961388882853545848730023170037005275466858005307771877564028164024812) (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785) := rfl
  have hBridge8 : q11EdgeS004G026082E0LogP6 = N3.frac (198415953909182445459812036536359687074227799340851557546384498015912219992089395423530234708950528831716108302419560618698118835521) (7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (637146412815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637146412814 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1186902226703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1186902226702 rfl
  have hInt15 : (0 : Int) * 1186902226703 ≤ (87390598927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87390598927 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G026082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87390598927 : Int) * (19259248698948327570958830413605982962956660966738942106961388882853545848730023170037005275466858005307771877564028164024812 : Int) * (22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 : Int) = (1683077278685139861451079281504449980923340656627398976781735070536330812546171267156121051776507340622710729348207735044824515568576724 : Int) * 1186902226703 * 19224395165983817132391330457316984933622575718790829479135776774770015707156388961605471304147615082607373078936719813719785 := rfl
  have hBridge21 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0) = N3.frac (1683077278685139861451079281504449980923340656627398976781735070536330812546171267156121051776507340622710729348207735044824515568576724) (22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1683077278685139861451079281504449980923340656627398976781735070536330812546171267156121051776507340622710729348207735044824515568576724 : Int) * (22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 : Int) = (3366154557370279722902158563008899961846681313254797953563470141072661625092342534312242103553014681245421458696415470089649031137153448 : Int) * 1 * 22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) = N3.frac (3366154557370279722902158563008899961846681313254797953563470141072661625092342534312242103553014681245421458696415470089649031137153448) (22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9276716399126146095929790723182938875194230973491068964330474888226931939772219346635375457647300061347732411900030227862658063980888265500205338143176105423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87390598927 : Int) * (198415953909182445459812036536359687074227799340851557546384498015912219992089395423530234708950528831716108302419560618698118835521 : Int) * (9276716399126146095929790723182938875194230973491068964330474888226931939772219346635375457647300061347732411900030227862658063980888265500205338143176105423 : Int) = (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967 : Int) * 1186902226703 * 7815906138195720327832799373919516867877885853230268699074456022443747069014482712005794242319692733474567112546142910126044028636171176385490241 := rfl
  have hBridge31 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) = N3.frac (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967) (9276716399126146095929790723182938875194230973491068964330474888226931939772219346635375457647300061347732411900030227862658063980888265500205338143176105423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1186902226703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (87390598927 : Int) * (87390598927 : Int) * (1408736895752539606250209 : Int) = (7637116780819773551329 : Int) * 1186902226703 * 1186902226703 := rfl
  have hBridge36 : (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) = N3.frac (7637116780819773551329) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G026082E0LogY ^ 2) = (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogY) := pow_two q11EdgeS004G026082E0LogY
  have hBridge38 : (q11EdgeS004G026082E0LogY ^ 2) = N3.frac (7637116780819773551329) (1408736895752539606250209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1408736895752539606250209 - (7637116780819773551329 : Int) * 1) * (1408736895752539606250209 : Int) = (1401099778971719832698880 : Int) * 1 * 1408736895752539606250209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2)) = N3.frac (1401099778971719832698880) (1408736895752539606250209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9276716399126146095929790723182938875194230973491068964330474888226931939772219346635375457647300061347732411900030227862658063980888265500205338143176105423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1408736895752539606250209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9226424987936247505491775065134433370834388745340538400521763673594253014213459309750107293962974426322734625712576086031118284002955340071512099758916239360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1401099778971719832698880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967 : Int) * 1408736895752539606250209 * (9226424987936247505491775065134433370834388745340538400521763673594253014213459309750107293962974426322734625712576086031118284002955340071512099758916239360 : Int) = (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967 : Int) * 9276716399126146095929790723182938875194230973491068964330474888226931939772219346635375457647300061347732411900030227862658063980888265500205338143176105423 * (1401099778971719832698880 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))) = N3.frac (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967) (9226424987936247505491775065134433370834388745340538400521763673594253014213459309750107293962974426322734625712576086031118284002955340071512099758916239360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9226424987936247505491775065134433370834388745340538400521763673594253014213459309750107293962974426322734625712576086031118284002955340071512099758916239360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4613212493968123752745887532567216685417194372670269200260881836797126507106729654875053646981487213161367312856288043015559142001477670035756049879458119680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967 : Int) * (4613212493968123752745887532567216685417194372670269200260881836797126507106729654875053646981487213161367312856288043015559142001477670035756049879458119680 : Int) = (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967 : Int) * 1 * 9226424987936247505491775065134433370834388745340538400521763673594253014213459309750107293962974426322734625712576086031118284002955340071512099758916239360 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2)))) = N3.frac (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967) (4613212493968123752745887532567216685417194372670269200260881836797126507106729654875053646981487213161367312856288043015559142001477670035756049879458119680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G026082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G026082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G026082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G026082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1274292825631 : Int) * 549755813888 - (637146412815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G026082E0LogUp - q11EdgeS004G026082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274292825630 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (637146412815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1274292825630 : Int) = (1 : Int) * 1099511627776 * (637146412815 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G026082E0LogUp - q11EdgeS004G026082E0LogDown) / q11EdgeS004G026082E0LogDown) = N3.frac (1) (1274292825630) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4613212493968123752745887532567216685417194372670269200260881836797126507106729654875053646981487213161367312856288043015559142001477670035756049879458119680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3366154557370279722902158563008899961846681313254797953563470141072661625092342534312242103553014681245421458696415470089649031137153448 : Int) * 4613212493968123752745887532567216685417194372670269200260881836797126507106729654875053646981487213161367312856288043015559142001477670035756049879458119680 - (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967 : Int) * 22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855) * (96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280 : Int) = (14291873958533412614658873929868325865204110152582078925946781573224854795490535459628956818170514616867351505617183973964924838545792881370834147387786006021 : Int) * 22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 * 4613212493968123752745887532567216685417194372670269200260881836797126507106729654875053646981487213161367312856288043015559142001477670035756049879458119680 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))))) = N3.frac (14291873958533412614658873929868325865204110152582078925946781573224854795490535459628956818170514616867351505617183973964924838545792881370834147387786006021) (96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G026082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14291873958533412614658873929868325865204110152582078925946781573224854795490535459628956818170514616867351505617183973964924838545792881370834147387786006021 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280) * (9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 : Int) = (14170890213612174744175191398400093576663156046748994083115267467284508178728986358440323402175802314018961945763257939273008594324919578485042100654722999029087955533356277 : Int) * 96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))))) + ((q11EdgeS004G026082E0LogK : Rat) * L2.lo)) = N3.frac (14170890213612174744175191398400093576663156046748994083115267467284508178728986358440323402175802314018961945763257939273008594324919578485042100654722999029087955533356277) (9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4613212493968123752745887532567216685417194372670269200260881836797126507106729654875053646981487213161367312856288043015559142001477670035756049879458119680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19375492474666119761532727636782310078752216365215130641095703714547931329848264550475225317322246295277742713996409780665348396406206214150175409493724102656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3366154557370279722902158563008899961846681313254797953563470141072661625092342534312242103553014681245421458696415470089649031137153448 : Int) * 4613212493968123752745887532567216685417194372670269200260881836797126507106729654875053646981487213161367312856288043015559142001477670035756049879458119680 + (17339689048795480873647485781756079665715067690430193432179347865038812081366875468187640039908070242217052297782042645708211280044399992085967 : Int) * 22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855) * (19375492474666119761532727636782310078752216365215130641095703714547931329848264550475225317322246295277742713996409780665348396406206214150175409493724102656 : Int) = (2858374791706828176319784668013003811921388781585607791757955928269801265620173417947274845388035699549805528913471418032286336867382525248919202437490723327 : Int) * 22817477429524581836098830266962232716818937772823056267482627134046083353542203230782303864680573700953638394475449734534832185786418855 * 4613212493968123752745887532567216685417194372670269200260881836797126507106729654875053646981487213161367312856288043015559142001477670035756049879458119680 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))))) = N3.frac (2858374791706828176319784668013003811921388781585607791757955928269801265620173417947274845388035699549805528913471418032286336867382525248919202437490723327) (19375492474666119761532727636782310078752216365215130641095703714547931329848264550475225317322246295277742713996409780665348396406206214150175409493724102656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19375492474666119761532727636782310078752216365215130641095703714547931329848264550475225317322246295277742713996409780665348396406206214150175409493724102656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274292825630 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2858374791706828176319784668013003811921388781585607791757955928269801265620173417947274845388035699549805528913471418032286336867382525248919202437490723327 : Int) * 1274292825630 + (1 : Int) * 19375492474666119761532727636782310078752216365215130641095703714547931329848264550475225317322246295277742713996409780665348396406206214150175409493724102656) * (96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280 : Int) = (14291873958610165371751283077326881931438571729531629604617840037383803486337097013545618362606211398088877321004390640448157117498391597210550622629680247291 : Int) * 19375492474666119761532727636782310078752216365215130641095703714547931329848264550475225317322246295277742713996409780665348396406206214150175409493724102656 * 1274292825630 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))))) + ((q11EdgeS004G026082E0LogUp - q11EdgeS004G026082E0LogDown) / q11EdgeS004G026082E0LogDown)) = N3.frac (14291873958610165371751283077326881931438571729531629604617840037383803486337097013545618362606211398088877321004390640448157117498391597210550622629680247291) (96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G026082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14291873958610165371751283077326881931438571729531629604617840037383803486337097013545618362606211398088877321004390640448157117498391597210550622629680247291 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280) * (9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 : Int) = (14170890213619494457508909132947252510669826889236078832285435450130873153443028887647757184537231473824858520600029821276412229930976060194176198631975606700015170546377483 : Int) * 96877462373330598807663638183911550393761081826075653205478518572739656649241322752376126586611231476388713569982048903326741982031031070750877047468620513280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))))) + ((q11EdgeS004G026082E0LogUp - q11EdgeS004G026082E0LogDown) / q11EdgeS004G026082E0LogDown)) + ((q11EdgeS004G026082E0LogK : Rat) * L2.hi)) = N3.frac (14170890213619494457508909132947252510669826889236078832285435450130873153443028887647757184537231473824858520600029821276412229930976060194176198631975606700015170546377483) (9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686452521200 : Int) * 9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 ≤ (14170890213612174744175191398400093576663156046748994083115267467284508178728986358440323402175802314018961945763257939273008594324919578485042100654722999029087955533356277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37433714688813338628054191217686001898251863943037205254299678582380657853554706191120718560141117347081714991492492692284015439768271959658153823365561156466388817149952 rfl
  have hInt114 : (14170890213612174744175191398400093576663156046748994083115267467284508178728986358440323402175802314018961945763257939273008594324919578485042100654722999029087955533356277 : Int) * 1099511627776 < ((1686452521200 : Int)+1) * 9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9201521055717013116265404955654982301950117908593779697428817098145262989268000884665062007976727118850267220134053858104104799680073405777661510890362438843533611182850047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))))) + ((q11EdgeS004G026082E0LogK : Rat) * L2.lo))) = N3.frac (1686452521200) 1099511627776 := root129_rdn_cert (1686452521200 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686452521201 : Int)-1) * 9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 < (14170890213619494457508909132947252510669826889236078832285435450130873153443028887647757184537231473824858520600029821276412229930976060194176198631975606700015170546377483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8085543637098491156293843957073305667510104680899101244019498751012362072011095910138613374453516319229135197740823850263798503645370906394141834425251891341757633483767807 rfl
  have hInt118 : (14170890213619494457508909132947252510669826889236078832285435450130873153443028887647757184537231473824858520600029821276412229930976060194176198631975606700015170546377483 : Int) * 1099511627776 ≤ (1686452521201 : Int) * 9238954770405826454893459146872668303848369772536816902683116776727643647121555590856182726536868236197348935125546350796388815119841677737319664713728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1153411133307335298599615189799362636338265091637715658663618025715281575110459680717569352083351916968213737384722500532590311474470771343177830288476108658242366516232192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))))) + ((q11EdgeS004G026082E0LogUp - q11EdgeS004G026082E0LogDown) / q11EdgeS004G026082E0LogDown)) + ((q11EdgeS004G026082E0LogK : Rat) * L2.hi))) = N3.frac (1686452521201) 1099511627776 := root129_rup_cert (1686452521201 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G026082E0LogPositive.lo = N3.frac (105403282575) (68719476736) := rfl
  have hBridge121 : q11EdgeS004G026082E0LogPositive.hi = N3.frac (1686452521201) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686452521200 : Int) * 68719476736 = (105403282575 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))))) + ((q11EdgeS004G026082E0LogK : Rat) * L2.lo))) = q11EdgeS004G026082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686452521201 : Int) * 1099511627776 = (1686452521201 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082E0LogY * q11EdgeS004G026082E0LogP6) / ((1 : Rat) - (q11EdgeS004G026082E0LogY ^ 2))))) + ((q11EdgeS004G026082E0LogUp - q11EdgeS004G026082E0LogDown) / q11EdgeS004G026082E0LogDown)) + ((q11EdgeS004G026082E0LogK : Rat) * L2.hi))) = q11EdgeS004G026082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G026082E0LogValue : QI := ⟨((105403282575 : Rat) / 68719476736), ((1686452521201 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082E0LogValue_exact : logI q11EdgeS004G026082E0LogArgument = q11EdgeS004G026082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082E0LogArgument q11EdgeS004G026082E0LogK q11EdgeS004G026082E0LogPositive q11EdgeS004G026082E0LogValue q11EdgeS004G026082E0LogK_exact q11EdgeS004G026082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E0LogArgument = N3.frac (167745198926275475290380284195909106095206961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (167745198926275475290380284195909106095206961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167745198926275475290380284195909106095206960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082E0LogPositive.lo = N3.frac (105403282575) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G026082E0LogPositive.hi = N3.frac (1686452521201) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G026082E0LogValue.lo = N3.frac (105403282575) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G026082E0LogValue.hi = N3.frac (1686452521201) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (105403282575 : Int) * 68719476736 = (105403282575 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G026082E0LogPositive.lo = q11EdgeS004G026082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1686452521201 : Int) * 1099511627776 = (1686452521201 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G026082E0LogPositive.hi = q11EdgeS004G026082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082E0AtanMagnitude : Rat := ((11879495581510531244281 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082E0AtanReduced : Rat := ((5159727091150000000000 : Rat) / 11879495581510531244281)
def q11EdgeS004G026082E0AtanRatio : Rat := ((-1560041399210531244281 : Rat) / 28918718254171062488562)
def q11EdgeS004G026082E0AtanDown : Rat := ((-59313958633 : Rat) / 1099511627776)
def q11EdgeS004G026082E0AtanUp : Rat := ((-7414244829 : Rat) / 137438953472)
def q11EdgeS004G026082E0AtanIndex : Nat := 2
theorem q11EdgeS004G026082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082E0AtanArgument = q11EdgeS004G026082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082E0AtanArgument = N3.frac (11879495581510531244281) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (11879495581510531244281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11879495581510531244281 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082E0AtanMagnitude = N3.frac (11879495581510531244281) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11879495581510531244281 : Int) * 5159727091150000000000 = (11879495581510531244281 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082E0AtanArgument = q11EdgeS004G026082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082E0AtanMagnitude = q11EdgeS004G026082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G026082E0AtanMagnitude = N3.frac (11879495581510531244281) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (11879495581510531244281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6719768490360531244280 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (11879495581510531244281 : Int) = (5159727091150000000000 : Int) * 1 * (11879495581510531244281 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082E0AtanMagnitude) = N3.frac (5159727091150000000000) (11879495581510531244281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082E0AtanReduced = N3.frac (5159727091150000000000) (11879495581510531244281) := rfl
  have hInt14 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 11879495581510531244281 = (5159727091150000000000 : Int) * 11879495581510531244281 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082E0AtanMagnitude) = q11EdgeS004G026082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082E0AtanIndex_exact : atIdx q11EdgeS004G026082E0AtanReduced = q11EdgeS004G026082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G026082E0AtanReduced = N3.frac (5159727091150000000000) (11879495581510531244281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11879495581510531244281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11879495581510531244280 rfl
  have hInt12 : (1 : Int) * 11879495581510531244281 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29398321147689468755719 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11879495581510531244281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11879495581510531244280 rfl
  have hInt24 : (3 : Int) * 11879495581510531244281 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5639329984668406267157 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11879495581510531244281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11879495581510531244280 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5159727091150000000000 : Int) * 8 < (5 : Int) * 11879495581510531244281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18119661178352656221404 rfl
  have hBridge37 : q11EdgeS004G026082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G026082E0AtanIndex]
theorem q11EdgeS004G026082E0AtanRatio_exact : (q11EdgeS004G026082E0AtanReduced - (q11EdgeS004G026082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082E0AtanReduced * ((q11EdgeS004G026082E0AtanIndex : Rat) / 4)) = q11EdgeS004G026082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G026082E0AtanReduced = N3.frac (5159727091150000000000) (11879495581510531244281) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G026082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G026082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23758991163021062488562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 2 - (1 : Int) * 11879495581510531244281) * (23758991163021062488562 : Int) = (-1560041399210531244281 : Int) * 11879495581510531244281 * 2 := rfl
  have hBridge16 : (q11EdgeS004G026082E0AtanReduced - ((q11EdgeS004G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1560041399210531244281) (23758991163021062488562) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (1 : Int) * (11879495581510531244281 : Int) = (2579863545575000000000 : Int) * 11879495581510531244281 * 2 := rfl
  have hBridge22 : (q11EdgeS004G026082E0AtanReduced * ((q11EdgeS004G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2579863545575000000000) (11879495581510531244281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11879495581510531244281 + (2579863545575000000000 : Int) * 1) * (11879495581510531244281 : Int) = (14459359127085531244281 : Int) * 1 * 11879495581510531244281 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082E0AtanReduced * ((q11EdgeS004G026082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14459359127085531244281) (11879495581510531244281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23758991163021062488562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11879495581510531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28918718254171062488562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14459359127085531244281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1560041399210531244281 : Int) * 11879495581510531244281 * (28918718254171062488562 : Int) = (-1560041399210531244281 : Int) * 23758991163021062488562 * (14459359127085531244281 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082E0AtanReduced - ((q11EdgeS004G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082E0AtanReduced * ((q11EdgeS004G026082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1560041399210531244281) (28918718254171062488562) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082E0AtanRatio = N3.frac (-1560041399210531244281) (28918718254171062488562) := rfl
  have hInt35 : (28918718254171062488562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28918718254171062488562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1560041399210531244281 : Int) * 28918718254171062488562 = (-1560041399210531244281 : Int) * 28918718254171062488562 := rfl
  have hBridge38 : ((q11EdgeS004G026082E0AtanReduced - ((q11EdgeS004G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082E0AtanReduced * ((q11EdgeS004G026082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082E0AtanDown_exact : rdn q11EdgeS004G026082E0AtanRatio = q11EdgeS004G026082E0AtanDown := by
  have hBridge1 : q11EdgeS004G026082E0AtanRatio = N3.frac (-1560041399210531244281) (28918718254171062488562) := rfl
  have hInt2 : 0 < (28918718254171062488562 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-59313958633 : Int) * 28918718254171062488562 ≤ (-1560041399210531244281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3364530431115502906690 rfl
  have hInt4 : (-1560041399210531244281 : Int) * 1099511627776 < ((-59313958633 : Int)+1) * 28918718254171062488562 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25554187823055559581871 rfl
  have hBridge5 : (rdn q11EdgeS004G026082E0AtanRatio) = N3.frac (-59313958633) 1099511627776 := root129_rdn_cert (-59313958633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59313958633 : Int) * 1099511627776 = (-59313958633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082E0AtanRatio) = q11EdgeS004G026082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082E0AtanUp_exact : rup q11EdgeS004G026082E0AtanRatio = q11EdgeS004G026082E0AtanUp := by
  have hBridge1 : q11EdgeS004G026082E0AtanRatio = N3.frac (-1560041399210531244281) (28918718254171062488562) := rfl
  have hInt2 : 0 < (28918718254171062488562 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-59313958632 : Int)-1) * 28918718254171062488562 < (-1560041399210531244281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3364530431115502906689 rfl
  have hInt4 : (-1560041399210531244281 : Int) * 1099511627776 ≤ (-59313958632 : Int) * 28918718254171062488562 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25554187823055559581872 rfl
  have hBridge5 : (rup q11EdgeS004G026082E0AtanRatio) = N3.frac (-59313958632) 1099511627776 := root129_rup_cert (-59313958632 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082E0AtanUp = N3.frac (-7414244829) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59313958632 : Int) * 137438953472 = (-7414244829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082E0AtanRatio) = q11EdgeS004G026082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082E0AtanH0 : Rat := ((8938831457088830724849295420574634877540418927684642974986214705714331083005899558058023785759722040355037731189342437867093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G026082E0AtanH1 : Rat := ((2462766254988913804856618187841009427577844329639113231316989570816807092662775691757134595024368123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G026082E0AtanH2 : Rat := ((1221885584080155615006003706628685321131472967389964594849411342008716677813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G026082E0AtanH3 : Rat := ((144361947227412148263102279913969023081565394642719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G026082E0AtanH4 : Rat := ((13266520704562465804709735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G026082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082E0AtanP1 : Rat := ((3518145688717235228689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G026082E0AtanP2 : Rat := ((12377349087039669398702224859336562128658721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G026082E0AtanP3 : Rat := ((43545317328316820382996267832074477960484140504912642397269246769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G026082E0AtanP4 : Rat := ((153198770422441737560619217356349597457099745759012688486837410493137967467470489355841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G026082E0AtanP5 : Rat := ((538975593678494892568933746929245341075260837066342806153403503993228841316171960756261750365103359932922449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G026082E0AtanP6 : Rat := ((1896194661223809147811202331529805420473705131108527025032020354534175187876004041110062584073387741334181420794361824408616939361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G026082E0AtanH6_exact : hsum (-q11EdgeS004G026082E0AtanDown ^ 2) 6 0 = q11EdgeS004G026082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge8 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (-3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082E0AtanH5_exact : hsum (-q11EdgeS004G026082E0AtanDown ^ 2) 5 1 = q11EdgeS004G026082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge8 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (-3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3518145688717235228689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH6)) = q11EdgeS004G026082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E0AtanDown ^ 2) 5 0 q11EdgeS004G026082E0AtanH6 q11EdgeS004G026082E0AtanH5 q11EdgeS004G026082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_56ed2289a444e84f : q11EdgeS004G026082E0AtanH4 = N3.frac (13266520704562465804709735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanH4_exact : hsum (-q11EdgeS004G026082E0AtanDown ^ 2) 4 2 = q11EdgeS004G026082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge8 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (-3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E0AtanH4 = N3.frac (13266520704562465804709735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56ed2289a444e84f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3518145688717235228689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3518145688717235228689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH5) = N3.frac (-3518145688717235228689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3518145688717235228689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266520704562465804709735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH5)) = N3.frac (13266520704562465804709735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266520704562465804709735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266520704562465804709735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH5)) = q11EdgeS004G026082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E0AtanDown ^ 2) 4 1 q11EdgeS004G026082E0AtanH5 q11EdgeS004G026082E0AtanH4 q11EdgeS004G026082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f078eca755acdbf : q11EdgeS004G026082E0AtanH3 = N3.frac (144361947227412148263102279913969023081565394642719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanH3_exact : hsum (-q11EdgeS004G026082E0AtanDown ^ 2) 3 3 = q11EdgeS004G026082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge8 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (-3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E0AtanH3 = N3.frac (144361947227412148263102279913969023081565394642719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f078eca755acdbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E0AtanH4 = N3.frac (13266520704562465804709735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56ed2289a444e84f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3518145688717235228689 : Int) * (13266520704562465804709735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-46673552621034377008931217848999409195989587415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH4) = N3.frac (-46673552621034377008931217848999409195989587415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-46673552621034377008931217848999409195989587415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144361947227412148263102279913969023081565394642719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH4)) = N3.frac (144361947227412148263102279913969023081565394642719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144361947227412148263102279913969023081565394642719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144361947227412148263102279913969023081565394642719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH4)) = q11EdgeS004G026082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E0AtanDown ^ 2) 3 2 q11EdgeS004G026082E0AtanH4 q11EdgeS004G026082E0AtanH3 q11EdgeS004G026082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c17ae16b509754c6 : q11EdgeS004G026082E0AtanH2 = N3.frac (1221885584080155615006003706628685321131472967389964594849411342008716677813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanH2_exact : hsum (-q11EdgeS004G026082E0AtanDown ^ 2) 2 4 = q11EdgeS004G026082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge8 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (-3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E0AtanH2 = N3.frac (1221885584080155615006003706628685321131472967389964594849411342008716677813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c17ae16b509754c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E0AtanH3 = N3.frac (144361947227412148263102279913969023081565394642719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f078eca755acdbf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3518145688717235228689 : Int) * (144361947227412148263102279913969023081565394642719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-507886362252945079044292277231442067394674628967868625772351097413765391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH3) = N3.frac (-507886362252945079044292277231442067394674628967868625772351097413765391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-507886362252945079044292277231442067394674628967868625772351097413765391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221885584080155615006003706628685321131472967389964594849411342008716677813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH3)) = N3.frac (1221885584080155615006003706628685321131472967389964594849411342008716677813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221885584080155615006003706628685321131472967389964594849411342008716677813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221885584080155615006003706628685321131472967389964594849411342008716677813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH3)) = q11EdgeS004G026082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E0AtanDown ^ 2) 2 3 q11EdgeS004G026082E0AtanH3 q11EdgeS004G026082E0AtanH2 q11EdgeS004G026082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a99c44dd8d2b798a : q11EdgeS004G026082E0AtanH1 = N3.frac (2462766254988913804856618187841009427577844329639113231316989570816807092662775691757134595024368123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanH1_exact : hsum (-q11EdgeS004G026082E0AtanDown ^ 2) 1 5 = q11EdgeS004G026082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge8 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (-3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E0AtanH1 = N3.frac (2462766254988913804856618187841009427577844329639113231316989570816807092662775691757134595024368123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a99c44dd8d2b798a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E0AtanH2 = N3.frac (1221885584080155615006003706628685321131472967389964594849411342008716677813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c17ae16b509754c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3518145688717235228689 : Int) * (1221885584080155615006003706628685321131472967389964594849411342008716677813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4298771499737340309631882784823264788279393682820717971843486217856690613864143519386615387377157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH2) = N3.frac (-4298771499737340309631882784823264788279393682820717971843486217856690613864143519386615387377157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4298771499737340309631882784823264788279393682820717971843486217856690613864143519386615387377157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462766254988913804856618187841009427577844329639113231316989570816807092662775691757134595024368123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH2)) = N3.frac (2462766254988913804856618187841009427577844329639113231316989570816807092662775691757134595024368123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462766254988913804856618187841009427577844329639113231316989570816807092662775691757134595024368123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462766254988913804856618187841009427577844329639113231316989570816807092662775691757134595024368123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH2)) = q11EdgeS004G026082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E0AtanDown ^ 2) 1 4 q11EdgeS004G026082E0AtanH2 q11EdgeS004G026082E0AtanH1 q11EdgeS004G026082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c234cc9bc09020a : q11EdgeS004G026082E0AtanH0 = N3.frac (8938831457088830724849295420574634877540418927684642974986214705714331083005899558058023785759722040355037731189342437867093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanH0_exact : hsum (-q11EdgeS004G026082E0AtanDown ^ 2) 0 6 = q11EdgeS004G026082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge8 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (-3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082E0AtanH0 = N3.frac (8938831457088830724849295420574634877540418927684642974986214705714331083005899558058023785759722040355037731189342437867093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c234cc9bc09020a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082E0AtanH1 = N3.frac (2462766254988913804856618187841009427577844329639113231316989570816807092662775691757134595024368123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a99c44dd8d2b798a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3518145688717235228689 : Int) * (2462766254988913804856618187841009427577844329639113231316989570816807092662775691757134595024368123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8664370482307538308464510415801267012011644468616496972019964699012927282455181333697363355955545570366759696227626680747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH1) = N3.frac (-8664370482307538308464510415801267012011644468616496972019964699012927282455181333697363355955545570366759696227626680747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8664370482307538308464510415801267012011644468616496972019964699012927282455181333697363355955545570366759696227626680747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938831457088830724849295420574634877540418927684642974986214705714331083005899558058023785759722040355037731189342437867093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH1)) = N3.frac (8938831457088830724849295420574634877540418927684642974986214705714331083005899558058023785759722040355037731189342437867093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938831457088830724849295420574634877540418927684642974986214705714331083005899558058023785759722040355037731189342437867093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938831457088830724849295420574634877540418927684642974986214705714331083005899558058023785759722040355037731189342437867093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082E0AtanDown ^ 2)) * q11EdgeS004G026082E0AtanH1)) = q11EdgeS004G026082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082E0AtanDown ^ 2) 0 5 q11EdgeS004G026082E0AtanH1 q11EdgeS004G026082E0AtanH0 q11EdgeS004G026082E0AtanH1_exact hBridge33
theorem q11EdgeS004G026082E0AtanP0_exact : (q11EdgeS004G026082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a1f3a3e9d490126d : q11EdgeS004G026082E0AtanP1 = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanP1_exact : (q11EdgeS004G026082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G026082E0AtanP1 = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1f3a3e9d490126d
  have hBridge2 : q11EdgeS004G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge10 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3518145688717235228689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E0AtanP0 * (q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3518145688717235228689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3518145688717235228689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E0AtanP0 * (q11EdgeS004G026082E0AtanDown ^ 2)) = q11EdgeS004G026082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0AtanDown ^ 2) 0 q11EdgeS004G026082E0AtanP0 q11EdgeS004G026082E0AtanP1 q11EdgeS004G026082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e40f52ea22e0b574 : q11EdgeS004G026082E0AtanP2 = N3.frac (12377349087039669398702224859336562128658721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanP2_exact : (q11EdgeS004G026082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G026082E0AtanP2 = N3.frac (12377349087039669398702224859336562128658721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e40f52ea22e0b574
  have hBridge2 : q11EdgeS004G026082E0AtanP1 = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1f3a3e9d490126d
  have hBridge3 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge10 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3518145688717235228689 : Int) * (3518145688717235228689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12377349087039669398702224859336562128658721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E0AtanP1 * (q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (12377349087039669398702224859336562128658721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12377349087039669398702224859336562128658721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12377349087039669398702224859336562128658721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E0AtanP1 * (q11EdgeS004G026082E0AtanDown ^ 2)) = q11EdgeS004G026082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0AtanDown ^ 2) 1 q11EdgeS004G026082E0AtanP1 q11EdgeS004G026082E0AtanP2 q11EdgeS004G026082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5cfd997cc19231bd : q11EdgeS004G026082E0AtanP3 = N3.frac (43545317328316820382996267832074477960484140504912642397269246769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanP3_exact : (q11EdgeS004G026082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G026082E0AtanP3 = N3.frac (43545317328316820382996267832074477960484140504912642397269246769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5cfd997cc19231bd
  have hBridge2 : q11EdgeS004G026082E0AtanP2 = N3.frac (12377349087039669398702224859336562128658721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e40f52ea22e0b574
  have hBridge3 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge10 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12377349087039669398702224859336562128658721 : Int) * (3518145688717235228689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (43545317328316820382996267832074477960484140504912642397269246769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E0AtanP2 * (q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (43545317328316820382996267832074477960484140504912642397269246769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43545317328316820382996267832074477960484140504912642397269246769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (43545317328316820382996267832074477960484140504912642397269246769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E0AtanP2 * (q11EdgeS004G026082E0AtanDown ^ 2)) = q11EdgeS004G026082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0AtanDown ^ 2) 2 q11EdgeS004G026082E0AtanP2 q11EdgeS004G026082E0AtanP3 q11EdgeS004G026082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_076f7a32e63376e6 : q11EdgeS004G026082E0AtanP4 = N3.frac (153198770422441737560619217356349597457099745759012688486837410493137967467470489355841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanP4_exact : (q11EdgeS004G026082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G026082E0AtanP4 = N3.frac (153198770422441737560619217356349597457099745759012688486837410493137967467470489355841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_076f7a32e63376e6
  have hBridge2 : q11EdgeS004G026082E0AtanP3 = N3.frac (43545317328316820382996267832074477960484140504912642397269246769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5cfd997cc19231bd
  have hBridge3 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge10 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43545317328316820382996267832074477960484140504912642397269246769 : Int) * (3518145688717235228689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (153198770422441737560619217356349597457099745759012688486837410493137967467470489355841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E0AtanP3 * (q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (153198770422441737560619217356349597457099745759012688486837410493137967467470489355841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153198770422441737560619217356349597457099745759012688486837410493137967467470489355841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (153198770422441737560619217356349597457099745759012688486837410493137967467470489355841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E0AtanP3 * (q11EdgeS004G026082E0AtanDown ^ 2)) = q11EdgeS004G026082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0AtanDown ^ 2) 3 q11EdgeS004G026082E0AtanP3 q11EdgeS004G026082E0AtanP4 q11EdgeS004G026082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_047ea3c09a189d74 : q11EdgeS004G026082E0AtanP5 = N3.frac (538975593678494892568933746929245341075260837066342806153403503993228841316171960756261750365103359932922449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanP5_exact : (q11EdgeS004G026082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G026082E0AtanP5 = N3.frac (538975593678494892568933746929245341075260837066342806153403503993228841316171960756261750365103359932922449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_047ea3c09a189d74
  have hBridge2 : q11EdgeS004G026082E0AtanP4 = N3.frac (153198770422441737560619217356349597457099745759012688486837410493137967467470489355841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_076f7a32e63376e6
  have hBridge3 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge10 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153198770422441737560619217356349597457099745759012688486837410493137967467470489355841 : Int) * (3518145688717235228689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (538975593678494892568933746929245341075260837066342806153403503993228841316171960756261750365103359932922449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E0AtanP4 * (q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (538975593678494892568933746929245341075260837066342806153403503993228841316171960756261750365103359932922449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (538975593678494892568933746929245341075260837066342806153403503993228841316171960756261750365103359932922449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (538975593678494892568933746929245341075260837066342806153403503993228841316171960756261750365103359932922449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E0AtanP4 * (q11EdgeS004G026082E0AtanDown ^ 2)) = q11EdgeS004G026082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0AtanDown ^ 2) 4 q11EdgeS004G026082E0AtanP4 q11EdgeS004G026082E0AtanP5 q11EdgeS004G026082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bf01e20373384916 : q11EdgeS004G026082E0AtanP6 = N3.frac (1896194661223809147811202331529805420473705131108527025032020354534175187876004041110062584073387741334181420794361824408616939361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanP6_exact : (q11EdgeS004G026082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G026082E0AtanP6 = N3.frac (1896194661223809147811202331529805420473705131108527025032020354534175187876004041110062584073387741334181420794361824408616939361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bf01e20373384916
  have hBridge2 : q11EdgeS004G026082E0AtanP5 = N3.frac (538975593678494892568933746929245341075260837066342806153403503993228841316171960756261750365103359932922449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_047ea3c09a189d74
  have hBridge3 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59313958633 : Int) * (-59313958633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3518145688717235228689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082E0AtanDown ^ 2) = (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanDown) := pow_two q11EdgeS004G026082E0AtanDown
  have hBridge10 : (q11EdgeS004G026082E0AtanDown ^ 2) = N3.frac (3518145688717235228689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (538975593678494892568933746929245341075260837066342806153403503993228841316171960756261750365103359932922449 : Int) * (3518145688717235228689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1896194661223809147811202331529805420473705131108527025032020354534175187876004041110062584073387741334181420794361824408616939361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082E0AtanP5 * (q11EdgeS004G026082E0AtanDown ^ 2)) = N3.frac (1896194661223809147811202331529805420473705131108527025032020354534175187876004041110062584073387741334181420794361824408616939361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1896194661223809147811202331529805420473705131108527025032020354534175187876004041110062584073387741334181420794361824408616939361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1896194661223809147811202331529805420473705131108527025032020354534175187876004041110062584073387741334181420794361824408616939361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082E0AtanP5 * (q11EdgeS004G026082E0AtanDown ^ 2)) = q11EdgeS004G026082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082E0AtanDown ^ 2) 5 q11EdgeS004G026082E0AtanP5 q11EdgeS004G026082E0AtanP6 q11EdgeS004G026082E0AtanP5_exact hBridge19
def q11EdgeS004G026082E0AtanSeries : QI := ⟨((-8332602488442365481133091101726180157360323870538724481646435712636830817952183874572803386823195018358960168172357905447637527987108132333563263769968003436817 : Rat) / (45045 * 2 ^ 520)), ((-8332602488301745538261382178768454020777072220876708784850626430226057256265010096467023770790389513686896435765327980477232484795155937701783951048481629613807 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G026082E0AtanShifted : QI := ⟨((6041819529619352721985899266920128756406030884192052167273963519009688904983085532409194015366892433832264259901609425037582169096305501835509546873146101986563621606478038463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1208363905926552656957954109675568143895359686176967226200988690339074834634508124040228199977005485917797038418192435834254432769556869529411944940886887784956132115336032781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G026082E0AtanPositive : QI := ⟨((3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651 : Rat) / (859165191650390625 * 2 ^ 520)), ((17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G026082E0AtanValue : QI := ⟨((1276579410435 : Rat) / 1099511627776), ((1276579410437 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bbe0d426f28e9edb : q11EdgeS004G026082E0AtanSeries.lo = N3.frac (-8332602488442365481133091101726180157360323870538724481646435712636830817952183874572803386823195018358960168172357905447637527987108132333563263769968003436817) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54cf80e369a954a1 : q11EdgeS004G026082E0AtanSeries.hi = N3.frac (-8332602488301745538261382178768454020777072220876708784850626430226057256265010096467023770790389513686896435765327980477232484795155937701783951048481629613807) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanSeries_exact : atser q11EdgeS004G026082E0AtanRatio = q11EdgeS004G026082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082E0AtanRatio q11EdgeS004G026082E0AtanDown q11EdgeS004G026082E0AtanUp q11EdgeS004G026082E0AtanH0 q11EdgeS004G026082E0AtanP6 q11EdgeS004G026082E0AtanSeries
    q11EdgeS004G026082E0AtanDown_exact q11EdgeS004G026082E0AtanUp_exact q11EdgeS004G026082E0AtanH0_exact q11EdgeS004G026082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E0AtanDown = N3.frac (-59313958633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082E0AtanUp = N3.frac (-7414244829) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G026082E0AtanH0 = N3.frac (8938831457088830724849295420574634877540418927684642974986214705714331083005899558058023785759722040355037731189342437867093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c234cc9bc09020a
  have hBridge7 : q11EdgeS004G026082E0AtanP6 = N3.frac (1896194661223809147811202331529805420473705131108527025032020354534175187876004041110062584073387741334181420794361824408616939361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bf01e20373384916
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-59313958633 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59313958632 rfl
  have hBridge11 : q11EdgeS004G026082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-59313958633 : Int) * (8938831457088830724849295420574634877540418927684642974986214705714331083005899558058023785759722040355037731189342437867093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-530197479273126020220050513735160230215511429062177131887706392799996102572678015681606604642282207579197064620918831250120126953963869 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanH0) = N3.frac (-530197479273126020220050513735160230215511429062177131887706392799996102572678015681606604642282207579197064620918831250120126953963869) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G026082E0AtanDown) = N3.frac (59313958633) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59313958633) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59313958633 : Int) * (1896194661223809147811202331529805420473705131108527025032020354534175187876004041110062584073387741334181420794361824408616939361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (112470811695944464947960637586352030316516517410811013396311810809254061078452306827743083511770005125664941021913943252607114830001423453513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G026082E0AtanDown) * q11EdgeS004G026082E0AtanP6) = N3.frac (112470811695944464947960637586352030316516517410811013396311810809254061078452306827743083511770005125664941021913943252607114830001423453513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (112470811695944464947960637586352030316516517410811013396311810809254061078452306827743083511770005125664941021913943252607114830001423453513 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (112470811695944464947960637586352030316516517410811013396311810809254061078452306827743083511770005125664941021913943252607114830001423453513 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G026082E0AtanDown) * q11EdgeS004G026082E0AtanP6) / (13 : Rat)) = N3.frac (112470811695944464947960637586352030316516517410811013396311810809254061078452306827743083511770005125664941021913943252607114830001423453513) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-530197479273126020220050513735160230215511429062177131887706392799996102572678015681606604642282207579197064620918831250120126953963869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (112470811695944464947960637586352030316516517410811013396311810809254061078452306827743083511770005125664941021913943252607114830001423453513 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8332602488442365481133091101726180157360323870538724481646435712636830817952183874572803386823195018358960168172357905447637527987108132333563263769968003436817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanH0) - (((-q11EdgeS004G026082E0AtanDown) * q11EdgeS004G026082E0AtanP6) / (13 : Rat))) = N3.frac (-8332602488442365481133091101726180157360323870538724481646435712636830817952183874572803386823195018358960168172357905447637527987108132333563263769968003436817) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-530197479273126020220050513735160230215511429062177131887706392799996102572678015681606604642282207579197064620918831250120126953963869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (112470811695944464947960637586352030316516517410811013396311810809254061078452306827743083511770005125664941021913943252607114830001423453513 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8332602488442364701710366048831038067993105397119154388186970055716507981511334966442160113148708702099391431606222384589596246123481391766257491860103470591727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanH0) + (((-q11EdgeS004G026082E0AtanDown) * q11EdgeS004G026082E0AtanP6) / (13 : Rat))) = N3.frac (-8332602488442364701710366048831038067993105397119154388186970055716507981511334966442160113148708702099391431606222384589596246123481391766257491860103470591727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7414244829 : Int) * 1099511627776 - (-59313958633 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G026082E0AtanUp - q11EdgeS004G026082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8332602488442364701710366048831038067993105397119154388186970055716507981511334966442160113148708702099391431606222384589596246123481391766257491860103470591727 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8332602488301745538261382178768454020777072220876708784850626430226057256265010096467023770790389513686896435765327980477232484795155937701783951048481629613807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanH0) + (((-q11EdgeS004G026082E0AtanDown) * q11EdgeS004G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G026082E0AtanUp - q11EdgeS004G026082E0AtanDown)) = N3.frac (-8332602488301745538261382178768454020777072220876708784850626430226057256265010096467023770790389513686896435765327980477232484795155937701783951048481629613807) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G026082E0AtanSeries.lo = N3.frac (-8332602488442365481133091101726180157360323870538724481646435712636830817952183874572803386823195018358960168172357905447637527987108132333563263769968003436817) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbe0d426f28e9edb
  have hBridge53 : q11EdgeS004G026082E0AtanSeries.hi = N3.frac (-8332602488301745538261382178768454020777072220876708784850626430226057256265010096467023770790389513686896435765327980477232484795155937701783951048481629613807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54cf80e369a954a1
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8332602488442365481133091101726180157360323870538724481646435712636830817952183874572803386823195018358960168172357905447637527987108132333563263769968003436817 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8332602488442365481133091101726180157360323870538724481646435712636830817952183874572803386823195018358960168172357905447637527987108132333563263769968003436817 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanH0) - (((-q11EdgeS004G026082E0AtanDown) * q11EdgeS004G026082E0AtanP6) / (13 : Rat))) = q11EdgeS004G026082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8332602488301745538261382178768454020777072220876708784850626430226057256265010096467023770790389513686896435765327980477232484795155937701783951048481629613807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8332602488301745538261382178768454020777072220876708784850626430226057256265010096467023770790389513686896435765327980477232484795155937701783951048481629613807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G026082E0AtanDown * q11EdgeS004G026082E0AtanH0) + (((-q11EdgeS004G026082E0AtanDown) * q11EdgeS004G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G026082E0AtanUp - q11EdgeS004G026082E0AtanDown)) = q11EdgeS004G026082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bb83321b7c40bb1e : q11EdgeS004G026082E0AtanShifted.lo = N3.frac (6041819529619352721985899266920128756406030884192052167273963519009688904983085532409194015366892433832264259901609425037582169096305501835509546873146101986563621606478038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e98c92d785d9df37 : q11EdgeS004G026082E0AtanShifted.hi = N3.frac (1208363905926552656957954109675568143895359686176967226200988690339074834634508124040228199977005485917797038418192435834254432769556869529411944940886887784956132115336032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanShifted_exact : atanS q11EdgeS004G026082E0AtanReduced = q11EdgeS004G026082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082E0AtanReduced q11EdgeS004G026082E0AtanRatio q11EdgeS004G026082E0AtanIndex q11EdgeS004G026082E0AtanSeries q11EdgeS004G026082E0AtanShifted
    q11EdgeS004G026082E0AtanIndex_exact q11EdgeS004G026082E0AtanRatio_exact q11EdgeS004G026082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082E0AtanSeries.lo = N3.frac (-8332602488442365481133091101726180157360323870538724481646435712636830817952183874572803386823195018358960168172357905447637527987108132333563263769968003436817) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbe0d426f28e9edb
  have hBridge9 : q11EdgeS004G026082E0AtanSeries.hi = N3.frac (-8332602488301745538261382178768454020777072220876708784850626430226057256265010096467023770790389513686896435765327980477232484795155937701783951048481629613807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54cf80e369a954a1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8332602488442365481133091101726180157360323870538724481646435712636830817952183874572803386823195018358960168172357905447637527987108132333563263769968003436817 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6041819529619352721985899266920128756406030884192052167273963519009688904983085532409194015366892433832264259901609425037582169096305501835509546873146101986563621606478038463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G026082E0AtanSeries.lo) = N3.frac (6041819529619352721985899266920128756406030884192052167273963519009688904983085532409194015366892433832264259901609425037582169096305501835509546873146101986563621606478038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8332602488301745538261382178768454020777072220876708784850626430226057256265010096467023770790389513686896435765327980477232484795155937701783951048481629613807 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1208363905926552656957954109675568143895359686176967226200988690339074834634508124040228199977005485917797038418192435834254432769556869529411944940886887784956132115336032781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G026082E0AtanSeries.hi) = N3.frac (1208363905926552656957954109675568143895359686176967226200988690339074834634508124040228199977005485917797038418192435834254432769556869529411944940886887784956132115336032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082E0AtanShifted.lo = N3.frac (6041819529619352721985899266920128756406030884192052167273963519009688904983085532409194015366892433832264259901609425037582169096305501835509546873146101986563621606478038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb83321b7c40bb1e
  have hBridge21 : q11EdgeS004G026082E0AtanShifted.hi = N3.frac (1208363905926552656957954109675568143895359686176967226200988690339074834634508124040228199977005485917797038418192435834254432769556869529411944940886887784956132115336032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e98c92d785d9df37
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6041819529619352721985899266920128756406030884192052167273963519009688904983085532409194015366892433832264259901609425037582169096305501835509546873146101986563621606478038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6041819529619352721985899266920128756406030884192052167273963519009688904983085532409194015366892433832264259901609425037582169096305501835509546873146101986563621606478038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G026082E0AtanSeries.lo) = q11EdgeS004G026082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1208363905926552656957954109675568143895359686176967226200988690339074834634508124040228199977005485917797038418192435834254432769556869529411944940886887784956132115336032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1208363905926552656957954109675568143895359686176967226200988690339074834634508124040228199977005485917797038418192435834254432769556869529411944940886887784956132115336032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G026082E0AtanSeries.hi) = q11EdgeS004G026082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c6e31d37df93d094 : q11EdgeS004G026082E0AtanPositive.lo = N3.frac (3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35fe254248a0c778 : q11EdgeS004G026082E0AtanPositive.hi = N3.frac (17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082E0AtanPositive_exact : atanP q11EdgeS004G026082E0AtanMagnitude = q11EdgeS004G026082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082E0AtanMagnitude q11EdgeS004G026082E0AtanReduced q11EdgeS004G026082E0AtanShifted q11EdgeS004G026082E0AtanPositive
    q11EdgeS004G026082E0AtanReduced_exact q11EdgeS004G026082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E0AtanMagnitude = N3.frac (11879495581510531244281) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (11879495581510531244281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6719768490360531244280 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082E0AtanShifted.lo = N3.frac (6041819529619352721985899266920128756406030884192052167273963519009688904983085532409194015366892433832264259901609425037582169096305501835509546873146101986563621606478038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb83321b7c40bb1e
  have hBridge24 : q11EdgeS004G026082E0AtanShifted.hi = N3.frac (1208363905926552656957954109675568143895359686176967226200988690339074834634508124040228199977005485917797038418192435834254432769556869529411944940886887784956132115336032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e98c92d785d9df37
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1208363905926552656957954109675568143895359686176967226200988690339074834634508124040228199977005485917797038418192435834254432769556869529411944940886887784956132115336032781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082E0AtanShifted.hi) = N3.frac (3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6041819529619352721985899266920128756406030884192052167273963519009688904983085532409194015366892433832264259901609425037582169096305501835509546873146101986563621606478038463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082E0AtanShifted.lo) = N3.frac (17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082E0AtanPositive.lo = N3.frac (3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6e31d37df93d094
  have hBridge46 : q11EdgeS004G026082E0AtanPositive.hi = N3.frac (17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35fe254248a0c778
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082E0AtanShifted.hi) = q11EdgeS004G026082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082E0AtanShifted.lo) = q11EdgeS004G026082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082E0AtanValue_exact : atanI q11EdgeS004G026082E0AtanArgument = q11EdgeS004G026082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082E0AtanArgument q11EdgeS004G026082E0AtanMagnitude q11EdgeS004G026082E0AtanPositive q11EdgeS004G026082E0AtanValue
    q11EdgeS004G026082E0AtanMagnitude_exact q11EdgeS004G026082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E0AtanArgument = N3.frac (11879495581510531244281) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (11879495581510531244281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11879495581510531244281 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082E0AtanPositive.lo = N3.frac (3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6e31d37df93d094
  have hBridge10 : q11EdgeS004G026082E0AtanPositive.hi = N3.frac (17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35fe254248a0c778
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1276579410435 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 276117386648229957601711129145976107039603607123462807823113461232936013559970451236589596703374700520156484930857663593237868083692277769668328043427869114081172486331826176 rfl
  have hInt13 : (3423910689765546729036639615897511547490526876609418085376567774995448596202432206481492989562971984379538326781378183047791410322389549552008809454836101043740851831093169651 : Int) * 1099511627776 < ((1276579410435 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2672880212005404253093171468726007969192369212156734261022383732284870923621000855257748429473032354657077328799661204378965958338495872832075342461840969285918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G026082E0AtanPositive.lo) = N3.frac (1276579410435) 1099511627776 := root129_rdn_cert (1276579410435 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1276579410437 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1380668758911198794561381706338267731421156427289623319280731834795935225783699824079406476226398352621880973531167796463352038124742942809628429630315041405000089241839992831 rfl
  have hInt17 : (17119553448841144208060794300911610555790773994686673992519618128144933175922753550037357105762519200316771016750653845752077891706689565270899320766023545921964889888299694657 : Int) * 1099511627776 ≤ (1276579410437 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13364319234356972258913031283021652649738707669111362024946754132793099460121156708392283654655636923264288095121426543397667093986197810199089922896029150594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G026082E0AtanPositive.hi) = N3.frac (1276579410437) 1099511627776 := root129_rup_cert (1276579410437 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082E0AtanValue.lo = N3.frac (1276579410435) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G026082E0AtanValue.hi = N3.frac (1276579410437) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276579410435 : Int) * 1099511627776 = (1276579410435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082E0AtanPositive.lo) = q11EdgeS004G026082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1276579410437 : Int) * 1099511627776 = (1276579410437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082E0AtanPositive.hi) = q11EdgeS004G026082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082E0 : EV := ⟨⟨((588870971039 : Rat) / 1099511627776), ((294435485521 : Rat) / 549755813888)⟩, ⟨((105403282575 : Rat) / 137438953472), ((1686452521201 : Rat) / 2199023255552)⟩, ⟨((1276579410435 : Rat) / 1099511627776), ((1276579410437 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G026082E0AtU_exact : edge q11EdgeS004G026082E0U q11EdgeS004G026082Y = q11EdgeS004G026082E0 := by
  refine q11Edge082_exact q11EdgeS004G026082E0U q11EdgeS004G026082Y q11EdgeS004G026082E0LogArgument q11EdgeS004G026082E0AtanArgument q11EdgeS004G026082E0LogValue q11EdgeS004G026082E0AtanValue q11EdgeS004G026082E0
    q11EdgeS004G026082E0LogArgument_exact q11EdgeS004G026082E0AtanArgument_exact q11EdgeS004G026082E0LogValue_exact q11EdgeS004G026082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082E0U = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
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
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (11879495581510531244281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11879495581510531244281 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082E0LogValue.lo = N3.frac (105403282575) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G026082E0LogValue.hi = N3.frac (1686452521201) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (105403282575 : Int) * (137438953472 : Int) = (105403282575 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.lo) = N3.frac (105403282575) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1686452521201 : Int) * (2199023255552 : Int) = (1686452521201 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.hi) = N3.frac (1686452521201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082E0AtanValue.lo = N3.frac (1276579410435) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G026082E0AtanValue.hi = N3.frac (1276579410437) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((105403282575 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-32035670897 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.lo) - (1 : Rat)) = N3.frac (-32035670897) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (826742355090016729955135651840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11879495581510531244281 : Int) * (-32035670897 : Int) * (826742355090016729955135651840000 : Int) = (-380567610871637017081422029390057 : Int) * 6015342333485144845000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.lo) - (1 : Rat))) = N3.frac (-380567610871637017081422029390057) (826742355090016729955135651840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (1276579410435 : Int) * (10334279438625209124439195648 : Int) = (10291877137540257040859765625 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082E0AtanValue.lo) = N3.frac (10291877137540257040859765625) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (826742355090016729955135651840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (826742355090016729955135651840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-380567610871637017081422029390057 : Int) * 10334279438625209124439195648 + (10291877137540257040859765625 : Int) * 826742355090016729955135651840000) * (826742355090016729955135651840000 : Int) = (442782560131583546187359220609943 : Int) * 826742355090016729955135651840000 * 10334279438625209124439195648 := rfl
  have hBridge57 : ((q11EdgeS004G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E0AtanValue.lo)) = N3.frac (442782560131583546187359220609943) (826742355090016729955135651840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1686452521201 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-512570734351 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.hi) - (1 : Rat)) = N3.frac (-512570734351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11879495581510531244281 : Int) * (-512570734351 : Int) * (13227877681440267679282170429440000 : Int) = (-6089081773934312777721241938996631 : Int) * 6015342333485144845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.hi) - (1 : Rat))) = N3.frac (-6089081773934312777721241938996631) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (1276579410437 : Int) * (10334279438625209124439195648 : Int) = (10291877137556381188019609375 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082E0AtanValue.hi) = N3.frac (10291877137556381188019609375) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6089081773934312777721241938996631 : Int) * 10334279438625209124439195648 + (10291877137556381188019609375 : Int) * 13227877681440267679282170429440000) * (13227877681440267679282170429440000 : Int) = (7084520962137855142943858061003369 : Int) * 13227877681440267679282170429440000 * 10334279438625209124439195648 := rfl
  have hBridge77 : ((q11EdgeS004G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E0AtanValue.hi)) = N3.frac (7084520962137855142943858061003369) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (826742355090016729955135651840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (588870971039 : Int) * 826742355090016729955135651840000 ≤ (442782560131583546187359220609943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174129593565645123692088438816768 rfl
  have hInt80 : (442782560131583546187359220609943 : Int) * 1099511627776 < ((588870971039 : Int)+1) * 826742355090016729955135651840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652612761524371606263047213023231 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E0AtanValue.lo))) = N3.frac (588870971039) 1099511627776 := root129_rdn_cert (588870971039 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13227877681440267679282170429440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((588870971042 : Int)-1) * 13227877681440267679282170429440000 < (7084520962137855142943858061003369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12084681389635278612924583162937343 rfl
  have hInt84 : (7084520962137855142943858061003369 : Int) * 1099511627776 ≤ (588870971042 : Int) * 13227877681440267679282170429440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1143196291804989066357587266502656 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E0AtanValue.hi))) = N3.frac (588870971042) 1099511627776 := root129_rup_cert (588870971042 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082E0.g.lo = N3.frac (588870971039) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (588870971039 : Int) * 1099511627776 = (588870971039 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E0AtanValue.lo))) = q11EdgeS004G026082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082E0.g.hi = N3.frac (294435485521) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (588870971042 : Int) * 549755813888 = (294435485521 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082E0AtanValue.hi))) = q11EdgeS004G026082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082E0.l.lo = N3.frac (105403282575) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (105403282575 : Int) * 137438953472 = (105403282575 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.lo) = q11EdgeS004G026082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082E0.l.hi = N3.frac (1686452521201) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1686452521201 : Int) * 2199023255552 = (1686452521201 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082E0LogValue.hi) = q11EdgeS004G026082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082E0.a.lo = N3.frac (1276579410435) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1276579410435 : Int) * 1099511627776 = (1276579410435 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G026082E0AtanValue.lo = q11EdgeS004G026082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082E0.a.hi = N3.frac (1276579410437) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1276579410437 : Int) * 1099511627776 = (1276579410437 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G026082E0AtanValue.hi = q11EdgeS004G026082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082E0_exact : edge (q11EdgeS004G026082X) q11EdgeS004G026082Y = q11EdgeS004G026082E0 := by
  rw [q11EdgeS004G026082E0U_exact]
  exact q11EdgeS004G026082E0AtU_exact

end Li2Lean.P0.Q11Data
end
