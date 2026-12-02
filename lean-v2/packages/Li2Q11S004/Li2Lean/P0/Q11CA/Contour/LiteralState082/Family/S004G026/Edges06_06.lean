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
def q11EdgeS004G026082P06U : Rat := ((5864153248025386399281 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082P06LogArgument : Rat := ((61011076971473929383920546498644454357316961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082P06AtanArgument : Rat := ((5864153248025386399281 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082P06U_exact : q11EdgeS004G026082X - pinnedEdge 6 = q11EdgeS004G026082P06U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 32 - (32 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (5864153248025386399281 : Int) * 6015342333485144845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G026082X - pinnedEdge 6) = N3.frac (5864153248025386399281) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082P06U = N3.frac (5864153248025386399281) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5864153248025386399281 : Int) * 6015342333485144845000 = (5864153248025386399281 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X - pinnedEdge 6) = q11EdgeS004G026082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082P06LogArgument_exact : q11EdgeS004G026082P06U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082P06LogArgument := by
  have hBridge1 : q11EdgeS004G026082P06U = N3.frac (5864153248025386399281) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5864153248025386399281 : Int) * (5864153248025386399281 : Int) * (36184343389018507536765812290630074025000000 : Int) = (34388293316326688975598046498644454357316961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082P06U * q11EdgeS004G026082P06U) = N3.frac (34388293316326688975598046498644454357316961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06U ^ 2) = (q11EdgeS004G026082P06U * q11EdgeS004G026082P06U) := pow_two q11EdgeS004G026082P06U
  have hBridge8 : (q11EdgeS004G026082P06U ^ 2) = N3.frac (34388293316326688975598046498644454357316961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((34388293316326688975598046498644454357316961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (61011076971473929383920546498644454357316961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082P06U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (61011076971473929383920546498644454357316961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082P06LogArgument = N3.frac (61011076971473929383920546498644454357316961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61011076971473929383920546498644454357316961 : Int) * 36184343389018507536765812290630074025000000 = (61011076971473929383920546498644454357316961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082P06U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082P06AtanArgument_exact : q11EdgeS004G026082P06U / q11EdgeS004G026082Y = q11EdgeS004G026082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G026082P06U = N3.frac (5864153248025386399281) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5864153248025386399281 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (5864153248025386399281 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082P06U / q11EdgeS004G026082Y) = N3.frac (5864153248025386399281) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082P06AtanArgument = N3.frac (5864153248025386399281) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5864153248025386399281 : Int) * 5159727091150000000000 = (5864153248025386399281 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082P06U / q11EdgeS004G026082Y) = q11EdgeS004G026082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082P06LogK : Int := 1
def q11EdgeS004G026082P06LogDown : Rat := ((926953238201 : Rat) / 1099511627776)
def q11EdgeS004G026082P06LogUp : Rat := ((463476619101 : Rat) / 549755813888)
def q11EdgeS004G026082P06LogY : Rat := ((-172558389575 : Rat) / 2026464865977)
theorem q11EdgeS004G026082P06LogK_exact : logRed q11EdgeS004G026082P06LogArgument = q11EdgeS004G026082P06LogK := by
  have hBridge1 : q11EdgeS004G026082P06LogArgument = N3.frac (61011076971473929383920546498644454357316961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15578946854233013176309784468317464043748641 : Int) * 61011076971473929383920546498644454357316961 + (-26267944548264850919894682175089714695903898 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082P06LogArgument.num = (61011076971473929383920546498644454357316961 : Int) ∧ q11EdgeS004G026082P06LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (15578946854233013176309784468317464043748641) (-26267944548264850919894682175089714695903898) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 61011076971473929383920546498644454357316961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (61011076971473929383920546498644454357316961 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 61011076971473929383920546498644454357316961 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (72368686778037015073531624581260148050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61011076971473929383920546498644454357316961 : Int) * 1 * (72368686778037015073531624581260148050000000 : Int) = (61011076971473929383920546498644454357316961 : Int) * 36184343389018507536765812290630074025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082P06LogArgument / pow2z (1 : Int)) = N3.frac (61011076971473929383920546498644454357316961) (72368686778037015073531624581260148050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (72368686778037015073531624581260148050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72368686778037015073531624581260148049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (61011076971473929383920546498644454357316961 : Int) * 3 ≤ (4 : Int) * 72368686778037015073531624581260148050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106441516197726272142364858829107229128049117 rfl
  have hBridge42 : (q11EdgeS004G026082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (72368686778037015073531624581260148050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72368686778037015073531624581260148049999999 rfl
  have hInt45 : (2 : Int) * 72368686778037015073531624581260148050000000 ≤ (61011076971473929383920546498644454357316961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38295857358347758004698390333413066971950883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G026082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 61011076971473929383920546498644454357316961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G026082P06LogDown_exact : rdn (q11EdgeS004G026082P06LogArgument / pow2z q11EdgeS004G026082P06LogK) = q11EdgeS004G026082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P06LogArgument = N3.frac (61011076971473929383920546498644454357316961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72368686778037015073531624581260148050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61011076971473929383920546498644454357316961 : Int) * 1 * (72368686778037015073531624581260148050000000 : Int) = (61011076971473929383920546498644454357316961 : Int) * 36184343389018507536765812290630074025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P06LogArgument / pow2z q11EdgeS004G026082P06LogK) = N3.frac (61011076971473929383920546498644454357316961) (72368686778037015073531624581260148050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (72368686778037015073531624581260148050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (926953238201 : Int) * 72368686778037015073531624581260148050000000 ≤ (61011076971473929383920546498644454357316961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16823966210969390596716491748732067033508736 rfl
  have hInt18 : (61011076971473929383920546498644454357316961 : Int) * 1099511627776 < ((926953238201 : Int)+1) * 72368686778037015073531624581260148050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55544720567067624476815132832528081016491263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082P06LogArgument / pow2z q11EdgeS004G026082P06LogK)) = N3.frac (926953238201) 1099511627776 := root129_rdn_cert (926953238201 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P06LogDown = N3.frac (926953238201) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (926953238201 : Int) * 1099511627776 = (926953238201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082P06LogArgument / pow2z q11EdgeS004G026082P06LogK)) = q11EdgeS004G026082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P06LogUp_exact : rup (q11EdgeS004G026082P06LogArgument / pow2z q11EdgeS004G026082P06LogK) = q11EdgeS004G026082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P06LogArgument = N3.frac (61011076971473929383920546498644454357316961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72368686778037015073531624581260148050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61011076971473929383920546498644454357316961 : Int) * 1 * (72368686778037015073531624581260148050000000 : Int) = (61011076971473929383920546498644454357316961 : Int) * 36184343389018507536765812290630074025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P06LogArgument / pow2z q11EdgeS004G026082P06LogK) = N3.frac (61011076971473929383920546498644454357316961) (72368686778037015073531624581260148050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (72368686778037015073531624581260148050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((926953238202 : Int)-1) * 72368686778037015073531624581260148050000000 < (61011076971473929383920546498644454357316961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16823966210969390596716491748732067033508735 rfl
  have hInt18 : (61011076971473929383920546498644454357316961 : Int) * 1099511627776 ≤ (926953238202 : Int) * 72368686778037015073531624581260148050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55544720567067624476815132832528081016491264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082P06LogArgument / pow2z q11EdgeS004G026082P06LogK)) = N3.frac (926953238202) 1099511627776 := root129_rup_cert (926953238202 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P06LogUp = N3.frac (463476619101) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (926953238202 : Int) * 549755813888 = (463476619101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082P06LogArgument / pow2z q11EdgeS004G026082P06LogK)) = q11EdgeS004G026082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P06LogY_exact : logCoordinate q11EdgeS004G026082P06LogDown = q11EdgeS004G026082P06LogY := by
  have hBridge1 : q11EdgeS004G026082P06LogDown = N3.frac (926953238201) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((926953238201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-172558389575 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082P06LogDown - (1 : Rat)) = N3.frac (-172558389575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((926953238201 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2026464865977 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082P06LogDown + (1 : Rat)) = N3.frac (2026464865977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172558389575 : Int) * 1099511627776 * (2026464865977 : Int) = (-172558389575 : Int) * 1099511627776 * (2026464865977 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082P06LogDown - (1 : Rat)) / (q11EdgeS004G026082P06LogDown + (1 : Rat))) = N3.frac (-172558389575) (2026464865977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082P06LogDown = ((q11EdgeS004G026082P06LogDown - (1 : Rat)) / (q11EdgeS004G026082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082P06LogDown = N3.frac (-172558389575) (2026464865977) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt23 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172558389575 : Int) * 2026464865977 = (-172558389575 : Int) * 2026464865977 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082P06LogDown = q11EdgeS004G026082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082P06LogH0 : Rat := ((910540586901440041809077626525233979414528608632710089537603317302778815540757487568482635302395833084013023067185183924852 : Rat) / 908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727)
def q11EdgeS004G026082P06LogH1 : Rat := ((74052892897922572547016653007928848253965473753733832210602336979508579687803519362871474393653221 : Rat) / 221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663)
def q11EdgeS004G026082P06LogH2 : Rat := ((54143485039220873808154708082303548653132331639393779093259699819860707872 : Rat) / 269314667069045252561602145536500535382017956107274353076122505519202586235)
def q11EdgeS004G026082P06LogH3 : Rat := ((1884389288297323775370483062743372344361688337149 : Rat) / 13116315198461359374263187027711699672535302282543)
def q11EdgeS004G026082P06LogH4 : Rat := ((50999041485685121786684 : Rat) / 456284428115464508018281)
def q11EdgeS004G026082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P06LogP1 : Rat := ((29776397812717468680625 : Rat) / 4106559853039180572164529)
def q11EdgeS004G026082P06LogP2 : Rat := ((886633866701205653048396314892677778250390625 : Rat) / 16863833826593176338338383321343613864688245791841)
def q11EdgeS004G026082P06LogP3 : Rat := ((26400762729123011695731855301868618024434114158429876582609619140625 : Rat) / 69252342960611636372983408852242994812518902999013405076717215704937807889)
def q11EdgeS004G026082P06LogP4 : Rat := ((786119613581531314538397987413924495421438807836312436327336416402366077576757965087890625 : Rat) / 284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281)
def q11EdgeS004G026082P06LogP5 : Rat := ((23407810342383410719800413725526171168731158299032450638003181379808387563276319332503891728321881198883056640625 : Rat) / 1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649)
def q11EdgeS004G026082P06LogP6 : Rat := ((697000272679450732624832439540474936136326347703872963294570765660074194447512697364114701674486309638142335646858940184116363525390625 : Rat) / 4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321)
theorem q11EdgeS004G026082P06LogH6_exact : hsum (q11EdgeS004G026082P06LogY ^ 2) 6 0 = q11EdgeS004G026082P06LogH6 := by
  have hBridge1 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt2 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge6 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge8 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082P06LogH5_exact : hsum (q11EdgeS004G026082P06LogY ^ 2) 5 1 = q11EdgeS004G026082P06LogH5 := by
  have hBridge1 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt2 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge6 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge8 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29776397812717468680625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4106559853039180572164529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH6)) = q11EdgeS004G026082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 5 0 q11EdgeS004G026082P06LogH6 q11EdgeS004G026082P06LogH5 q11EdgeS004G026082P06LogH6_exact hBridge32
theorem q11EdgeS004G026082P06LogH4_exact : hsum (q11EdgeS004G026082P06LogY ^ 2) 4 2 = q11EdgeS004G026082P06LogH4 := by
  have hBridge1 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt2 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge6 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge8 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P06LogH4 = N3.frac (50999041485685121786684) (456284428115464508018281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29776397812717468680625 : Int) * (1 : Int) * (4106559853039180572164529 : Int) = (2706945255701588061875 : Int) * 4106559853039180572164529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH5) = N3.frac (2706945255701588061875) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456284428115464508018281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4106559853039180572164529 + (2706945255701588061875 : Int) * 9) * (456284428115464508018281 : Int) = (50999041485685121786684 : Int) * 9 * 4106559853039180572164529 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH5)) = N3.frac (50999041485685121786684) (456284428115464508018281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456284428115464508018281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456284428115464508018281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50999041485685121786684 : Int) * 456284428115464508018281 = (50999041485685121786684 : Int) * 456284428115464508018281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH5)) = q11EdgeS004G026082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 4 1 q11EdgeS004G026082P06LogH5 q11EdgeS004G026082P06LogH4 q11EdgeS004G026082P06LogH5_exact hBridge32
theorem q11EdgeS004G026082P06LogH3_exact : hsum (q11EdgeS004G026082P06LogY ^ 2) 3 3 = q11EdgeS004G026082P06LogH3 := by
  have hBridge1 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt2 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge6 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge8 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P06LogH3 = N3.frac (1884389288297323775370483062743372344361688337149) (13116315198461359374263187027711699672535302282543) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P06LogH4 = N3.frac (50999041485685121786684) (456284428115464508018281) := rfl
  have hInt19 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456284428115464508018281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1873759314065908482037598146815957096076471754649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29776397812717468680625 : Int) * (50999041485685121786684 : Int) * (1873759314065908482037598146815957096076471754649 : Int) = (1518567747345041904697845132487892612173797500 : Int) * 4106559853039180572164529 * 456284428115464508018281 := rfl
  have hBridge23 : ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH4) = N3.frac (1518567747345041904697845132487892612173797500) (1873759314065908482037598146815957096076471754649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1873759314065908482037598146815957096076471754649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13116315198461359374263187027711699672535302282543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1873759314065908482037598146815957096076471754649 + (1518567747345041904697845132487892612173797500 : Int) * 7) * (13116315198461359374263187027711699672535302282543 : Int) = (1884389288297323775370483062743372344361688337149 : Int) * 7 * 1873759314065908482037598146815957096076471754649 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH4)) = N3.frac (1884389288297323775370483062743372344361688337149) (13116315198461359374263187027711699672535302282543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13116315198461359374263187027711699672535302282543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13116315198461359374263187027711699672535302282543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1884389288297323775370483062743372344361688337149 : Int) * 13116315198461359374263187027711699672535302282543 = (1884389288297323775370483062743372344361688337149 : Int) * 13116315198461359374263187027711699672535302282543 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH4)) = q11EdgeS004G026082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 3 2 q11EdgeS004G026082P06LogH4 q11EdgeS004G026082P06LogH3 q11EdgeS004G026082P06LogH4_exact hBridge32
theorem q11EdgeS004G026082P06LogH2_exact : hsum (q11EdgeS004G026082P06LogY ^ 2) 2 4 = q11EdgeS004G026082P06LogH2 := by
  have hBridge1 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt2 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge6 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge8 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P06LogH2 = N3.frac (54143485039220873808154708082303548653132331639393779093259699819860707872) (269314667069045252561602145536500535382017956107274353076122505519202586235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P06LogH3 = N3.frac (1884389288297323775370483062743372344361688337149) (13116315198461359374263187027711699672535302282543) := rfl
  have hInt19 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13116315198461359374263187027711699672535302282543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53862933413809050512320429107300107076403591221454870615224501103840517247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29776397812717468680625 : Int) * (1884389288297323775370483062743372344361688337149 : Int) * (53862933413809050512320429107300107076403591221454870615224501103840517247 : Int) = (56110325082364659166855795000688315345748083587781695607039743204038125 : Int) * 4106559853039180572164529 * 13116315198461359374263187027711699672535302282543 := rfl
  have hBridge23 : ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH3) = N3.frac (56110325082364659166855795000688315345748083587781695607039743204038125) (53862933413809050512320429107300107076403591221454870615224501103840517247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53862933413809050512320429107300107076403591221454870615224501103840517247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (269314667069045252561602145536500535382017956107274353076122505519202586235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53862933413809050512320429107300107076403591221454870615224501103840517247 + (56110325082364659166855795000688315345748083587781695607039743204038125 : Int) * 5) * (269314667069045252561602145536500535382017956107274353076122505519202586235 : Int) = (54143485039220873808154708082303548653132331639393779093259699819860707872 : Int) * 5 * 53862933413809050512320429107300107076403591221454870615224501103840517247 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH3)) = N3.frac (54143485039220873808154708082303548653132331639393779093259699819860707872) (269314667069045252561602145536500535382017956107274353076122505519202586235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269314667069045252561602145536500535382017956107274353076122505519202586235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (269314667069045252561602145536500535382017956107274353076122505519202586235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54143485039220873808154708082303548653132331639393779093259699819860707872 : Int) * 269314667069045252561602145536500535382017956107274353076122505519202586235 = (54143485039220873808154708082303548653132331639393779093259699819860707872 : Int) * 269314667069045252561602145536500535382017956107274353076122505519202586235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH3)) = q11EdgeS004G026082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 2 3 q11EdgeS004G026082P06LogH3 q11EdgeS004G026082P06LogH2 q11EdgeS004G026082P06LogH3_exact hBridge32
theorem q11EdgeS004G026082P06LogH1_exact : hsum (q11EdgeS004G026082P06LogY ^ 2) 1 5 = q11EdgeS004G026082P06LogH1 := by
  have hBridge1 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt2 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge6 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge8 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P06LogH1 = N3.frac (74052892897922572547016653007928848253965473753733832210602336979508579687803519362871474393653221) (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P06LogH2 = N3.frac (54143485039220873808154708082303548653132331639393779093259699819860707872) (269314667069045252561602145536500535382017956107274353076122505519202586235) := rfl
  have hInt19 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (269314667069045252561602145536500535382017956107274353076122505519202586235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29776397812717468680625 : Int) * (54143485039220873808154708082303548653132331639393779093259699819860707872 : Int) * (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 : Int) = (322439589898951483164279036841699695961731491547324329310759053524950184336966197662440478276000 : Int) * 4106559853039180572164529 * 269314667069045252561602145536500535382017956107274353076122505519202586235 := rfl
  have hBridge23 : ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH2) = N3.frac (322439589898951483164279036841699695961731491547324329310759053524950184336966197662440478276000) (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 + (322439589898951483164279036841699695961731491547324329310759053524950184336966197662440478276000 : Int) * 3) * (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 : Int) = (74052892897922572547016653007928848253965473753733832210602336979508579687803519362871474393653221 : Int) * 3 * 221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH2)) = N3.frac (74052892897922572547016653007928848253965473753733832210602336979508579687803519362871474393653221) (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74052892897922572547016653007928848253965473753733832210602336979508579687803519362871474393653221 : Int) * 221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 = (74052892897922572547016653007928848253965473753733832210602336979508579687803519362871474393653221 : Int) * 221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH2)) = q11EdgeS004G026082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 1 4 q11EdgeS004G026082P06LogH2 q11EdgeS004G026082P06LogH1 q11EdgeS004G026082P06LogH2_exact hBridge32
theorem q11EdgeS004G026082P06LogH0_exact : hsum (q11EdgeS004G026082P06LogY ^ 2) 0 6 = q11EdgeS004G026082P06LogH0 := by
  have hBridge1 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt2 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge6 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge8 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P06LogH0 = N3.frac (910540586901440041809077626525233979414528608632710089537603317302778815540757487568482635302395833084013023067185183924852) (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P06LogH1 = N3.frac (74052892897922572547016653007928848253965473753733832210602336979508579687803519362871474393653221) (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663) := rfl
  have hInt19 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29776397812717468680625 : Int) * (74052892897922572547016653007928848253965473753733832210602336979508579687803519362871474393653221 : Int) * (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 : Int) = (2205028398111102659898334874681569659614559701424871951644549028802291946900370025371981869613900833815815300344651543125 : Int) * 4106559853039180572164529 * 221191359924070863191557121913261445674011226786559523643874733777950888510399659495627101746131663 := rfl
  have hBridge23 : ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH1) = N3.frac (2205028398111102659898334874681569659614559701424871951644549028802291946900370025371981869613900833815815300344651543125) (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 + (2205028398111102659898334874681569659614559701424871951644549028802291946900370025371981869613900833815815300344651543125 : Int) * 1) * (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 : Int) = (910540586901440041809077626525233979414528608632710089537603317302778815540757487568482635302395833084013023067185183924852 : Int) * 1 * 908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH1)) = N3.frac (910540586901440041809077626525233979414528608632710089537603317302778815540757487568482635302395833084013023067185183924852) (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (910540586901440041809077626525233979414528608632710089537603317302778815540757487568482635302395833084013023067185183924852 : Int) * 908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 = (910540586901440041809077626525233979414528608632710089537603317302778815540757487568482635302395833084013023067185183924852 : Int) * 908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P06LogY ^ 2) * q11EdgeS004G026082P06LogH1)) = q11EdgeS004G026082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 0 5 q11EdgeS004G026082P06LogH1 q11EdgeS004G026082P06LogH0 q11EdgeS004G026082P06LogH1_exact hBridge32
theorem q11EdgeS004G026082P06LogP0_exact : (q11EdgeS004G026082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P06LogP0 := by
  have hBridge1 : q11EdgeS004G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082P06LogP1_exact : (q11EdgeS004G026082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P06LogP1 := by
  have hBridge1 : q11EdgeS004G026082P06LogP1 = N3.frac (29776397812717468680625) (4106559853039180572164529) := rfl
  have hBridge2 : q11EdgeS004G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt4 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge8 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge10 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29776397812717468680625 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 1 * 4106559853039180572164529 := rfl
  have hBridge15 : (q11EdgeS004G026082P06LogP0 * (q11EdgeS004G026082P06LogY ^ 2)) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29776397812717468680625 : Int) * 4106559853039180572164529 = (29776397812717468680625 : Int) * 4106559853039180572164529 := rfl
  have hBridge19 : (q11EdgeS004G026082P06LogP0 * (q11EdgeS004G026082P06LogY ^ 2)) = q11EdgeS004G026082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 0 q11EdgeS004G026082P06LogP0 q11EdgeS004G026082P06LogP1 q11EdgeS004G026082P06LogP0_exact hBridge19
theorem q11EdgeS004G026082P06LogP2_exact : (q11EdgeS004G026082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P06LogP2 := by
  have hBridge1 : q11EdgeS004G026082P06LogP2 = N3.frac (886633866701205653048396314892677778250390625) (16863833826593176338338383321343613864688245791841) := rfl
  have hBridge2 : q11EdgeS004G026082P06LogP1 = N3.frac (29776397812717468680625) (4106559853039180572164529) := rfl
  have hBridge3 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt4 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge8 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge10 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge9.trans hBridge8
  have hInt11 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16863833826593176338338383321343613864688245791841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29776397812717468680625 : Int) * (29776397812717468680625 : Int) * (16863833826593176338338383321343613864688245791841 : Int) = (886633866701205653048396314892677778250390625 : Int) * 4106559853039180572164529 * 4106559853039180572164529 := rfl
  have hBridge15 : (q11EdgeS004G026082P06LogP1 * (q11EdgeS004G026082P06LogY ^ 2)) = N3.frac (886633866701205653048396314892677778250390625) (16863833826593176338338383321343613864688245791841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16863833826593176338338383321343613864688245791841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16863833826593176338338383321343613864688245791841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (886633866701205653048396314892677778250390625 : Int) * 16863833826593176338338383321343613864688245791841 = (886633866701205653048396314892677778250390625 : Int) * 16863833826593176338338383321343613864688245791841 := rfl
  have hBridge19 : (q11EdgeS004G026082P06LogP1 * (q11EdgeS004G026082P06LogY ^ 2)) = q11EdgeS004G026082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 1 q11EdgeS004G026082P06LogP1 q11EdgeS004G026082P06LogP2 q11EdgeS004G026082P06LogP1_exact hBridge19
theorem q11EdgeS004G026082P06LogP3_exact : (q11EdgeS004G026082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P06LogP3 := by
  have hBridge1 : q11EdgeS004G026082P06LogP3 = N3.frac (26400762729123011695731855301868618024434114158429876582609619140625) (69252342960611636372983408852242994812518902999013405076717215704937807889) := rfl
  have hBridge2 : q11EdgeS004G026082P06LogP2 = N3.frac (886633866701205653048396314892677778250390625) (16863833826593176338338383321343613864688245791841) := rfl
  have hBridge3 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt4 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge8 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge10 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge9.trans hBridge8
  have hInt11 : (16863833826593176338338383321343613864688245791841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69252342960611636372983408852242994812518902999013405076717215704937807889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (886633866701205653048396314892677778250390625 : Int) * (29776397812717468680625 : Int) * (69252342960611636372983408852242994812518902999013405076717215704937807889 : Int) = (26400762729123011695731855301868618024434114158429876582609619140625 : Int) * 16863833826593176338338383321343613864688245791841 * 4106559853039180572164529 := rfl
  have hBridge15 : (q11EdgeS004G026082P06LogP2 * (q11EdgeS004G026082P06LogY ^ 2)) = N3.frac (26400762729123011695731855301868618024434114158429876582609619140625) (69252342960611636372983408852242994812518902999013405076717215704937807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69252342960611636372983408852242994812518902999013405076717215704937807889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69252342960611636372983408852242994812518902999013405076717215704937807889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26400762729123011695731855301868618024434114158429876582609619140625 : Int) * 69252342960611636372983408852242994812518902999013405076717215704937807889 = (26400762729123011695731855301868618024434114158429876582609619140625 : Int) * 69252342960611636372983408852242994812518902999013405076717215704937807889 := rfl
  have hBridge19 : (q11EdgeS004G026082P06LogP2 * (q11EdgeS004G026082P06LogY ^ 2)) = q11EdgeS004G026082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 2 q11EdgeS004G026082P06LogP2 q11EdgeS004G026082P06LogP3 q11EdgeS004G026082P06LogP2_exact hBridge19
theorem q11EdgeS004G026082P06LogP4_exact : (q11EdgeS004G026082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P06LogP4 := by
  have hBridge1 : q11EdgeS004G026082P06LogP4 = N3.frac (786119613581531314538397987413924495421438807836312436327336416402366077576757965087890625) (284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281) := rfl
  have hBridge2 : q11EdgeS004G026082P06LogP3 = N3.frac (26400762729123011695731855301868618024434114158429876582609619140625) (69252342960611636372983408852242994812518902999013405076717215704937807889) := rfl
  have hBridge3 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt4 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge8 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge10 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge9.trans hBridge8
  have hInt11 : (69252342960611636372983408852242994812518902999013405076717215704937807889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26400762729123011695731855301868618024434114158429876582609619140625 : Int) * (29776397812717468680625 : Int) * (284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281 : Int) = (786119613581531314538397987413924495421438807836312436327336416402366077576757965087890625 : Int) * 69252342960611636372983408852242994812518902999013405076717215704937807889 * 4106559853039180572164529 := rfl
  have hBridge15 : (q11EdgeS004G026082P06LogP3 * (q11EdgeS004G026082P06LogY ^ 2)) = N3.frac (786119613581531314538397987413924495421438807836312436327336416402366077576757965087890625) (284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (786119613581531314538397987413924495421438807836312436327336416402366077576757965087890625 : Int) * 284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281 = (786119613581531314538397987413924495421438807836312436327336416402366077576757965087890625 : Int) * 284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281 := rfl
  have hBridge19 : (q11EdgeS004G026082P06LogP3 * (q11EdgeS004G026082P06LogY ^ 2)) = q11EdgeS004G026082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 3 q11EdgeS004G026082P06LogP3 q11EdgeS004G026082P06LogP4 q11EdgeS004G026082P06LogP3_exact hBridge19
theorem q11EdgeS004G026082P06LogP5_exact : (q11EdgeS004G026082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P06LogP5 := by
  have hBridge1 : q11EdgeS004G026082P06LogP5 = N3.frac (23407810342383410719800413725526171168731158299032450638003181379808387563276319332503891728321881198883056640625) (1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649) := rfl
  have hBridge2 : q11EdgeS004G026082P06LogP4 = N3.frac (786119613581531314538397987413924495421438807836312436327336416402366077576757965087890625) (284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281) := rfl
  have hBridge3 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt4 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge8 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge10 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge9.trans hBridge8
  have hInt11 : (284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (786119613581531314538397987413924495421438807836312436327336416402366077576757965087890625 : Int) * (29776397812717468680625 : Int) * (1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649 : Int) = (23407810342383410719800413725526171168731158299032450638003181379808387563276319332503891728321881198883056640625 : Int) * 284388891330948252674859156745621858723728720154147958970696086285936856656228133637234845102169281 * 4106559853039180572164529 := rfl
  have hBridge15 : (q11EdgeS004G026082P06LogP4 * (q11EdgeS004G026082P06LogY ^ 2)) = N3.frac (23407810342383410719800413725526171168731158299032450638003181379808387563276319332503891728321881198883056640625) (1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23407810342383410719800413725526171168731158299032450638003181379808387563276319332503891728321881198883056640625 : Int) * 1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649 = (23407810342383410719800413725526171168731158299032450638003181379808387563276319332503891728321881198883056640625 : Int) * 1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649 := rfl
  have hBridge19 : (q11EdgeS004G026082P06LogP4 * (q11EdgeS004G026082P06LogY ^ 2)) = q11EdgeS004G026082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 4 q11EdgeS004G026082P06LogP4 q11EdgeS004G026082P06LogP5 q11EdgeS004G026082P06LogP4_exact hBridge19
theorem q11EdgeS004G026082P06LogP6_exact : (q11EdgeS004G026082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P06LogP6 := by
  have hBridge1 : q11EdgeS004G026082P06LogP6 = N3.frac (697000272679450732624832439540474936136326347703872963294570765660074194447512697364114701674486309638142335646858940184116363525390625) (4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321) := rfl
  have hBridge2 : q11EdgeS004G026082P06LogP5 = N3.frac (23407810342383410719800413725526171168731158299032450638003181379808387563276319332503891728321881198883056640625) (1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649) := rfl
  have hBridge3 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hInt4 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge8 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge10 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge9.trans hBridge8
  have hInt11 : (1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23407810342383410719800413725526171168731158299032450638003181379808387563276319332503891728321881198883056640625 : Int) * (29776397812717468680625 : Int) * (4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321 : Int) = (697000272679450732624832439540474936136326347703872963294570765660074194447512697364114701674486309638142335646858940184116363525390625 : Int) * 1167860003789994350334659089264995955399175205768795279753375559209398387477816293983999411556433912893110695700223541633649 * 4106559853039180572164529 := rfl
  have hBridge15 : (q11EdgeS004G026082P06LogP5 * (q11EdgeS004G026082P06LogY ^ 2)) = N3.frac (697000272679450732624832439540474936136326347703872963294570765660074194447512697364114701674486309638142335646858940184116363525390625) (4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (697000272679450732624832439540474936136326347703872963294570765660074194447512697364114701674486309638142335646858940184116363525390625 : Int) * 4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321 = (697000272679450732624832439540474936136326347703872963294570765660074194447512697364114701674486309638142335646858940184116363525390625 : Int) * 4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321 := rfl
  have hBridge19 : (q11EdgeS004G026082P06LogP5 * (q11EdgeS004G026082P06LogY ^ 2)) = q11EdgeS004G026082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06LogY ^ 2) 5 q11EdgeS004G026082P06LogP5 q11EdgeS004G026082P06LogP6 q11EdgeS004G026082P06LogP5_exact hBridge19
def q11EdgeS004G026082P06LogPositive : QI := ⟨((71802083365 : Rat) / 137438953472), ((287208333461 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082P06LogPositive_exact : logPos q11EdgeS004G026082P06LogArgument q11EdgeS004G026082P06LogK = q11EdgeS004G026082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082P06LogArgument q11EdgeS004G026082P06LogK q11EdgeS004G026082P06LogDown q11EdgeS004G026082P06LogUp q11EdgeS004G026082P06LogY q11EdgeS004G026082P06LogH0 q11EdgeS004G026082P06LogP6 q11EdgeS004G026082P06LogPositive
    q11EdgeS004G026082P06LogDown_exact q11EdgeS004G026082P06LogUp_exact q11EdgeS004G026082P06LogY_exact q11EdgeS004G026082P06LogH0_exact q11EdgeS004G026082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P06LogDown = N3.frac (926953238201) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P06LogUp = N3.frac (463476619101) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P06LogY = N3.frac (-172558389575) (2026464865977) := rfl
  have hBridge7 : q11EdgeS004G026082P06LogH0 = N3.frac (910540586901440041809077626525233979414528608632710089537603317302778815540757487568482635302395833084013023067185183924852) (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727) := rfl
  have hBridge8 : q11EdgeS004G026082P06LogP6 = N3.frac (697000272679450732624832439540474936136326347703872963294570765660074194447512697364114701674486309638142335646858940184116363525390625) (4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (926953238201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926953238200 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2026464865977 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026464865976 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172558389575 : Int) * 1 < (0 : Int) * 2026464865977 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172558389574 rfl
  have hBridge16 : q11EdgeS004G026082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082P06LogY) = N3.frac (172558389575) (2026464865977) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172558389575) (2026464865977))
  have hInt18 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172558389575 : Int) * (910540586901440041809077626525233979414528608632710089537603317302778815540757487568482635302395833084013023067185183924852 : Int) * (1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 : Int) = (-157121417318387832862995104849357678587839758063425895718462884838945245082139094830440446074133468096167792938800802366372638940217900 : Int) * 2026464865977 * 908335558503328939149179291650552409754914048931285217585958768273976523593857117543110653432781932250197207766840532381727 := rfl
  have hBridge22 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0) = N3.frac (-157121417318387832862995104849357678587839758063425895718462884838945245082139094830440446074133468096167792938800802366372638940217900) (1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-157121417318387832862995104849357678587839758063425895718462884838945245082139094830440446074133468096167792938800802366372638940217900 : Int) * (1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 : Int) = (-314242834636775665725990209698715357175679516126851791436925769677890490164278189660880892148266936192335585877601604732745277880435800 : Int) * 1 * 1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) = N3.frac (-314242834636775665725990209698715357175679516126851791436925769677890490164278189660880892148266936192335585877601604732745277880435800) (1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9718696517910649957537661368695934943042342794802568632826471123015206837957972220358605708060802468593375930752420280988687846500118608073527601299350573350617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172558389575 : Int) * (697000272679450732624832439540474936136326347703872963294570765660074194447512697364114701674486309638142335646858940184116363525390625 : Int) * (9718696517910649957537661368695934943042342794802568632826471123015206837957972220358605708060802468593375930752420280988687846500118608073527601299350573350617 : Int) = (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375 : Int) * 2026464865977 * 4795887005534176065337689115503619983658244215731055388447225808922311230222525544962358994875826643359885393418756486369460325835531261348670636321 := rfl
  have hBridge32 : ((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) = N3.frac (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375) (9718696517910649957537661368695934943042342794802568632826471123015206837957972220358605708060802468593375930752420280988687846500118608073527601299350573350617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2026464865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172558389575 : Int) * (-172558389575 : Int) * (4106559853039180572164529 : Int) = (29776397812717468680625 : Int) * 2026464865977 * 2026464865977 := rfl
  have hBridge37 : (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) = N3.frac (29776397812717468680625) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082P06LogY ^ 2) = (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogY) := pow_two q11EdgeS004G026082P06LogY
  have hBridge39 : (q11EdgeS004G026082P06LogY ^ 2) = N3.frac (29776397812717468680625) (4106559853039180572164529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4106559853039180572164529 - (29776397812717468680625 : Int) * 1) * (4106559853039180572164529 : Int) = (4076783455226463103483904 : Int) * 1 * 4106559853039180572164529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2)) = N3.frac (4076783455226463103483904) (4106559853039180572164529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9718696517910649957537661368695934943042342794802568632826471123015206837957972220358605708060802468593375930752420280988687846500118608073527601299350573350617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4106559853039180572164529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9648226882962017804736622052720255749978203953856279208468328789648994142006118067211645934642426972668544834943550839462251943466139432542964922026881022164992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4076783455226463103483904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375 : Int) * 4106559853039180572164529 * (9648226882962017804736622052720255749978203953856279208468328789648994142006118067211645934642426972668544834943550839462251943466139432542964922026881022164992 : Int) = (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375 : Int) * 9718696517910649957537661368695934943042342794802568632826471123015206837957972220358605708060802468593375930752420280988687846500118608073527601299350573350617 * (4076783455226463103483904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))) = N3.frac (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375) (9648226882962017804736622052720255749978203953856279208468328789648994142006118067211645934642426972668544834943550839462251943466139432542964922026881022164992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9648226882962017804736622052720255749978203953856279208468328789648994142006118067211645934642426972668544834943550839462251943466139432542964922026881022164992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4824113441481008902368311026360127874989101976928139604234164394824497071003059033605822967321213486334272417471775419731125971733069716271482461013440511082496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375 : Int) * (4824113441481008902368311026360127874989101976928139604234164394824497071003059033605822967321213486334272417471775419731125971733069716271482461013440511082496 : Int) = (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375 : Int) * 1 * 9648226882962017804736622052720255749978203953856279208468328789648994142006118067211645934642426972668544834943550839462251943466139432542964922026881022164992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2)))) = N3.frac (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375) (4824113441481008902368311026360127874989101976928139604234164394824497071003059033605822967321213486334272417471775419731125971733069716271482461013440511082496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G026082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G026082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((463476619101 : Int) * 1099511627776 - (926953238201 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G026082P06LogUp - q11EdgeS004G026082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (926953238201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (926953238201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (926953238201 : Int) = (1 : Int) * 1099511627776 * (926953238201 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082P06LogUp - q11EdgeS004G026082P06LogDown) / q11EdgeS004G026082P06LogDown) = N3.frac (1) (926953238201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4824113441481008902368311026360127874989101976928139604234164394824497071003059033605822967321213486334272417471775419731125971733069716271482461013440511082496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-314242834636775665725990209698715357175679516126851791436925769677890490164278189660880892148266936192335585877601604732745277880435800 : Int) * 4824113441481008902368311026360127874989101976928139604234164394824497071003059033605822967321213486334272417471775419731125971733069716271482461013440511082496 - (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375 : Int) * 1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279) * (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 : Int) = (-5764949951268867605421987409205713448711541305135791988677422780177530368134061573586337938168335997003597562349520529037325049121222743182368990165947743275025 : Int) * 1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 * 4824113441481008902368311026360127874989101976928139604234164394824497071003059033605822967321213486334272417471775419731125971733069716271482461013440511082496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))))) = N3.frac (-5764949951268867605421987409205713448711541305135791988677422780177530368134061573586337938168335997003597562349520529037325049121222743182368990165947743275025) (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5764949951268867605421987409205713448711541305135791988677422780177530368134061573586337938168335997003597562349520529037325049121222743182368990165947743275025 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472) * (16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 : Int) = (8412263137520983056911463319657789654951801863085069194025574526975161813417092500150203120879502190188218326063341518722492418031358154855550723930649474451698328469102803387 : Int) * 33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))))) + ((q11EdgeS004G026082P06LogK : Rat) * L2.lo)) = N3.frac (8412263137520983056911463319657789654951801863085069194025574526975161813417092500150203120879502190188218326063341518722492418031358154855550723930649474451698328469102803387) (16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4824113441481008902368311026360127874989101976928139604234164394824497071003059033605822967321213486334272417471775419731125971733069716271482461013440511082496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-314242834636775665725990209698715357175679516126851791436925769677890490164278189660880892148266936192335585877601604732745277880435800 : Int) * 4824113441481008902368311026360127874989101976928139604234164394824497071003059033605822967321213486334272417471775419731125971733069716271482461013440511082496 + (120273244586901888617294998421322908010335447216421817536494217663177114868878197921515980316530913456542642433851094625362373684346675872802734375 : Int) * 1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279) * (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 : Int) = (-5764949951267183779997770782765071318733642784423647292416392874732019449086777093978173643397434773279166129561128932043251133796467669950788136703728504993775 : Int) * 1840710095824591921381287201664180484152006285584691318537691218827371835501470042082487265828343333315662978669050122917667733658802279 * 4824113441481008902368311026360127874989101976928139604234164394824497071003059033605822967321213486334272417471775419731125971733069716271482461013440511082496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))))) = N3.frac (-5764949951267183779997770782765071318733642784423647292416392874732019449086777093978173643397434773279166129561128932043251133796467669950788136703728504993775) (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (926953238201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5764949951267183779997770782765071318733642784423647292416392874732019449086777093978173643397434773279166129561128932043251133796467669950788136703728504993775 : Int) * 926953238201 + (1 : Int) * 33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472) * (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 : Int) = (-5764949951230753901230742130684991505563579881339272856778963540172085742358385683531841355235636506977919288371725490050816628596930790770023491380199591966703 : Int) * 33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 * 926953238201 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))))) + ((q11EdgeS004G026082P06LogUp - q11EdgeS004G026082P06LogDown) / q11EdgeS004G026082P06LogDown)) = N3.frac (-5764949951230753901230742130684991505563579881339272856778963540172085742358385683531841355235636506977919288371725490050816628596930790770023491380199591966703) (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5764949951230753901230742130684991505563579881339272856778963540172085742358385683531841355235636506977919288371725490050816628596930790770023491380199591966703 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472) * (16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 : Int) = (8412263137539157087322713468722372959101686850430306938844921409720876765411661821219094675916867580613384949536052859336262105420061682473226209821934245094084944807400687173 : Int) * 33768794090367062316578177184520895124923713838496977229639150763771479497021413235240760771248494404339906922302427938117881802131488013900377227094083577577472 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))))) + ((q11EdgeS004G026082P06LogUp - q11EdgeS004G026082P06LogDown) / q11EdgeS004G026082P06LogDown)) + ((q11EdgeS004G026082P06LogK : Rat) * L2.hi)) = N3.frac (8412263137539157087322713468722372959101686850430306938844921409720876765411661821219094675916867580613384949536052859336262105420061682473226209821934245094084944807400687173) (16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (574416666920 : Int) * 16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 ≤ (8412263137520983056911463319657789654951801863085069194025574526975161813417092500150203120879502190188218326063341518722492418031358154855550723930649474451698328469102803387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10668236001374617580230552859444710980384845840592633454300428683881672797818541989798942728026410618218642055435238744598314153376917810836939307791445102761545474325256077312 rfl
  have hInt115 : (8412263137520983056911463319657789654951801863085069194025574526975161813417092500150203120879502190188218326063341518722492418031358154855550723930649474451698328469102803387 : Int) * 1099511627776 < ((574416666920 : Int)+1) * 16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5433979808622493891221290967097616483205639655211665532916115831619101345887499935269321647301889096985552453261521403506297149061574017080339567127532433238454525674743922687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))))) + ((q11EdgeS004G026082P06LogK : Rat) * L2.lo))) = N3.frac (574416666920) 1099511627776 := root129_rdn_cert (574416666920 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((574416666922 : Int)-1) * 16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 < (8412263137539157087322713468722372959101686850430306938844921409720876765411661821219094675916867580613384949536052859336262105420061682473226209821934245094084944807400687173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14548577952101684209901341529894921835941874032823736572016339324831510774640625979884191281558829793520983581159566496813777336122170864577900773841793278400248365046193717247 rfl
  have hInt119 : (8412263137539157087322713468722372959101686850430306938844921409720876765411661821219094675916867580613384949536052859336262105420061682473226209821934245094084944807400687173 : Int) * 1099511627776 ≤ (574416666922 : Int) * 16102215809997111471451843826542327463590485495804298987216544515500774143706041925068264375328299715204194508696760148104611302438491827917278874918977536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1553637857895427261550502296647405627648611462980562415200205190669263369065415945184073093769469921683210927537193651290833966316320963339378101077184257599751634953806282752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))))) + ((q11EdgeS004G026082P06LogUp - q11EdgeS004G026082P06LogDown) / q11EdgeS004G026082P06LogDown)) + ((q11EdgeS004G026082P06LogK : Rat) * L2.hi))) = N3.frac (574416666922) 1099511627776 := root129_rup_cert (574416666922 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082P06LogPositive.lo = N3.frac (71802083365) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G026082P06LogPositive.hi = N3.frac (287208333461) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (574416666920 : Int) * 137438953472 = (71802083365 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))))) + ((q11EdgeS004G026082P06LogK : Rat) * L2.lo))) = q11EdgeS004G026082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (574416666922 : Int) * 549755813888 = (287208333461 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082P06LogY * q11EdgeS004G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P06LogY) * q11EdgeS004G026082P06LogP6) / ((1 : Rat) - (q11EdgeS004G026082P06LogY ^ 2))))) + ((q11EdgeS004G026082P06LogUp - q11EdgeS004G026082P06LogDown) / q11EdgeS004G026082P06LogDown)) + ((q11EdgeS004G026082P06LogK : Rat) * L2.hi))) = q11EdgeS004G026082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082P06LogValue : QI := ⟨((71802083365 : Rat) / 137438953472), ((287208333461 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082P06LogValue_exact : logI q11EdgeS004G026082P06LogArgument = q11EdgeS004G026082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082P06LogArgument q11EdgeS004G026082P06LogK q11EdgeS004G026082P06LogPositive q11EdgeS004G026082P06LogValue q11EdgeS004G026082P06LogK_exact q11EdgeS004G026082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P06LogArgument = N3.frac (61011076971473929383920546498644454357316961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (61011076971473929383920546498644454357316961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61011076971473929383920546498644454357316960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P06LogPositive.lo = N3.frac (71802083365) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G026082P06LogPositive.hi = N3.frac (287208333461) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G026082P06LogValue.lo = N3.frac (71802083365) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G026082P06LogValue.hi = N3.frac (287208333461) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (71802083365 : Int) * 137438953472 = (71802083365 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G026082P06LogPositive.lo = q11EdgeS004G026082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (287208333461 : Int) * 549755813888 = (287208333461 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G026082P06LogPositive.hi = q11EdgeS004G026082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082P06AtanMagnitude : Rat := ((5864153248025386399281 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082P06AtanReduced : Rat := ((5159727091150000000000 : Rat) / 5864153248025386399281)
def q11EdgeS004G026082P06AtanRatio : Rat := ((3046448620523840802157 : Rat) / 38935794265551545597124)
def q11EdgeS004G026082P06AtanDown : Rat := ((86028954715 : Rat) / 1099511627776)
def q11EdgeS004G026082P06AtanUp : Rat := ((21507238679 : Rat) / 274877906944)
def q11EdgeS004G026082P06AtanIndex : Nat := 3
theorem q11EdgeS004G026082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082P06AtanArgument = q11EdgeS004G026082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082P06AtanArgument = N3.frac (5864153248025386399281) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (5864153248025386399281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5864153248025386399281 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P06AtanMagnitude = N3.frac (5864153248025386399281) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5864153248025386399281 : Int) * 5159727091150000000000 = (5864153248025386399281 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082P06AtanArgument = q11EdgeS004G026082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082P06AtanMagnitude = q11EdgeS004G026082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G026082P06AtanMagnitude = N3.frac (5864153248025386399281) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (5864153248025386399281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704426156875386399280 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5864153248025386399281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5864153248025386399281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (5864153248025386399281 : Int) = (5159727091150000000000 : Int) * 1 * (5864153248025386399281 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082P06AtanMagnitude) = N3.frac (5159727091150000000000) (5864153248025386399281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082P06AtanReduced = N3.frac (5159727091150000000000) (5864153248025386399281) := rfl
  have hInt14 : (5864153248025386399281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5864153248025386399281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 5864153248025386399281 = (5159727091150000000000 : Int) * 5864153248025386399281 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082P06AtanMagnitude) = q11EdgeS004G026082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082P06AtanIndex_exact : atIdx q11EdgeS004G026082P06AtanReduced = q11EdgeS004G026082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G026082P06AtanReduced = N3.frac (5159727091150000000000) (5864153248025386399281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5864153248025386399281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5864153248025386399280 rfl
  have hInt12 : (1 : Int) * 5864153248025386399281 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35413663481174613600719 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5864153248025386399281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5864153248025386399280 rfl
  have hInt24 : (3 : Int) * 5864153248025386399281 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23685356985123840802157 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5864153248025386399281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5864153248025386399280 rfl
  have hInt36 : (5 : Int) * 5864153248025386399281 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11957050489073068003595 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G026082P06AtanIndex]
theorem q11EdgeS004G026082P06AtanRatio_exact : (q11EdgeS004G026082P06AtanReduced - (q11EdgeS004G026082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082P06AtanReduced * ((q11EdgeS004G026082P06AtanIndex : Rat) / 4)) = q11EdgeS004G026082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G026082P06AtanReduced = N3.frac (5159727091150000000000) (5864153248025386399281) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G026082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G026082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5864153248025386399281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23456612992101545597124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 4 - (3 : Int) * 5864153248025386399281) * (23456612992101545597124 : Int) = (3046448620523840802157 : Int) * 5864153248025386399281 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082P06AtanReduced - ((q11EdgeS004G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3046448620523840802157) (23456612992101545597124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5864153248025386399281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1954717749341795466427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (3 : Int) * (1954717749341795466427 : Int) = (1289931772787500000000 : Int) * 5864153248025386399281 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082P06AtanReduced * ((q11EdgeS004G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1289931772787500000000) (1954717749341795466427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1954717749341795466427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1954717749341795466427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1954717749341795466427 + (1289931772787500000000 : Int) * 1) * (1954717749341795466427 : Int) = (3244649522129295466427 : Int) * 1 * 1954717749341795466427 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082P06AtanReduced * ((q11EdgeS004G026082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3244649522129295466427) (1954717749341795466427) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23456612992101545597124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1954717749341795466427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38935794265551545597124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3244649522129295466427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3046448620523840802157 : Int) * 1954717749341795466427 * (38935794265551545597124 : Int) = (3046448620523840802157 : Int) * 23456612992101545597124 * (3244649522129295466427 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P06AtanReduced - ((q11EdgeS004G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P06AtanReduced * ((q11EdgeS004G026082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3046448620523840802157) (38935794265551545597124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082P06AtanRatio = N3.frac (3046448620523840802157) (38935794265551545597124) := rfl
  have hInt35 : (38935794265551545597124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38935794265551545597124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3046448620523840802157 : Int) * 38935794265551545597124 = (3046448620523840802157 : Int) * 38935794265551545597124 := rfl
  have hBridge38 : ((q11EdgeS004G026082P06AtanReduced - ((q11EdgeS004G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P06AtanReduced * ((q11EdgeS004G026082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082P06AtanDown_exact : rdn q11EdgeS004G026082P06AtanRatio = q11EdgeS004G026082P06AtanDown := by
  have hBridge1 : q11EdgeS004G026082P06AtanRatio = N3.frac (3046448620523840802157) (38935794265551545597124) := rfl
  have hInt2 : 0 < (38935794265551545597124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86028954715 : Int) * 38935794265551545597124 ≤ (3046448620523840802157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24427321521890411673172 rfl
  have hInt4 : (3046448620523840802157 : Int) * 1099511627776 < ((86028954715 : Int)+1) * 38935794265551545597124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14508472743661133923951 rfl
  have hBridge5 : (rdn q11EdgeS004G026082P06AtanRatio) = N3.frac (86028954715) 1099511627776 := root129_rdn_cert (86028954715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86028954715 : Int) * 1099511627776 = (86028954715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082P06AtanRatio) = q11EdgeS004G026082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082P06AtanUp_exact : rup q11EdgeS004G026082P06AtanRatio = q11EdgeS004G026082P06AtanUp := by
  have hBridge1 : q11EdgeS004G026082P06AtanRatio = N3.frac (3046448620523840802157) (38935794265551545597124) := rfl
  have hInt2 : 0 < (38935794265551545597124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86028954716 : Int)-1) * 38935794265551545597124 < (3046448620523840802157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24427321521890411673171 rfl
  have hInt4 : (3046448620523840802157 : Int) * 1099511627776 ≤ (86028954716 : Int) * 38935794265551545597124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14508472743661133923952 rfl
  have hBridge5 : (rup q11EdgeS004G026082P06AtanRatio) = N3.frac (86028954716) 1099511627776 := root129_rup_cert (86028954716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P06AtanUp = N3.frac (21507238679) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86028954716 : Int) * 274877906944 = (21507238679 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082P06AtanRatio) = q11EdgeS004G026082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082P06AtanH0 : Rat := ((162350980026762194882820580447271461485526693556931426297221666847563420147098398238361486892817333139812797347490391117963 : Rat) / (63 * 2 ^ 400))
def q11EdgeS004G026082P06AtanH1 : Rat := ((44691682157711933087526861020895011845583479576662558167293273442438838963350153868307803601345661 : Rat) / (63 * 2 ^ 320))
def q11EdgeS004G026082P06AtanH2 : Rat := ((110826926547436419989866951846037499501751777650595176225294290647602228263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G026082P06AtanH3 : Rat := ((13091197785028183574668388530226293138395403525709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G026082P06AtanH4 : Rat := ((1202870471483338294107901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G026082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P06AtanP1 : Rat := ((7400981049355520731225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G026082P06AtanP2 : Rat := ((54774520492919544789772090100380758690000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G026082P06AtanP3 : Rat := ((405385188155633167248951431860792415122520642403544920295707015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G026082P06AtanP4 : Rat := ((3000248095229263171926211925046349405114375969372234052281208130292635992048362500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G026082P06AtanP5 : Rat := ((22204779296156774442331844360527010149220713259308015347116481445599381795213298577999057843968369348134765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G026082P06AtanP6 : Rat := ((164337150775978105552724920763453134668170616125015588779675474628151522791277858962791860558359178243026590515101389089843994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G026082P06AtanH6_exact : hsum (-q11EdgeS004G026082P06AtanDown ^ 2) 6 0 = q11EdgeS004G026082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge8 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (-7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082P06AtanH5_exact : hsum (-q11EdgeS004G026082P06AtanDown ^ 2) 5 1 = q11EdgeS004G026082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge8 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (-7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7400981049355520731225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH6)) = q11EdgeS004G026082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P06AtanDown ^ 2) 5 0 q11EdgeS004G026082P06AtanH6 q11EdgeS004G026082P06AtanH5 q11EdgeS004G026082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cbe89b9de72a81f8 : q11EdgeS004G026082P06AtanH4 = N3.frac (1202870471483338294107901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanH4_exact : hsum (-q11EdgeS004G026082P06AtanDown ^ 2) 4 2 = q11EdgeS004G026082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge8 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (-7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P06AtanH4 = N3.frac (1202870471483338294107901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbe89b9de72a81f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7400981049355520731225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-672816459032320066475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH5) = N3.frac (-672816459032320066475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-672816459032320066475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202870471483338294107901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH5)) = N3.frac (1202870471483338294107901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202870471483338294107901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202870471483338294107901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH5)) = q11EdgeS004G026082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P06AtanDown ^ 2) 4 1 q11EdgeS004G026082P06AtanH5 q11EdgeS004G026082P06AtanH4 q11EdgeS004G026082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b5f8b53483e79d2 : q11EdgeS004G026082P06AtanH3 = N3.frac (13091197785028183574668388530226293138395403525709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanH3_exact : hsum (-q11EdgeS004G026082P06AtanDown ^ 2) 3 3 = q11EdgeS004G026082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge8 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (-7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P06AtanH3 = N3.frac (13091197785028183574668388530226293138395403525709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b5f8b53483e79d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P06AtanH4 = N3.frac (1202870471483338294107901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbe89b9de72a81f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-7400981049355520731225 : Int) * (1202870471483338294107901 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-8902421564277527023539280602893434072569908725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH4) = N3.frac (-8902421564277527023539280602893434072569908725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-8902421564277527023539280602893434072569908725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13091197785028183574668388530226293138395403525709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH4)) = N3.frac (13091197785028183574668388530226293138395403525709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13091197785028183574668388530226293138395403525709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13091197785028183574668388530226293138395403525709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH4)) = q11EdgeS004G026082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P06AtanDown ^ 2) 3 2 q11EdgeS004G026082P06AtanH4 q11EdgeS004G026082P06AtanH3 q11EdgeS004G026082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_773bb4e94f61734a : q11EdgeS004G026082P06AtanH2 = N3.frac (110826926547436419989866951846037499501751777650595176225294290647602228263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanH2_exact : hsum (-q11EdgeS004G026082P06AtanDown ^ 2) 2 4 = q11EdgeS004G026082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge8 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (-7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P06AtanH2 = N3.frac (110826926547436419989866951846037499501751777650595176225294290647602228263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_773bb4e94f61734a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P06AtanH3 = N3.frac (13091197785028183574668388530226293138395403525709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b5f8b53483e79d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-7400981049355520731225 : Int) * (13091197785028183574668388530226293138395403525709 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-96887706720358554776158140153273399075941570513763627273380006766563525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH3) = N3.frac (-96887706720358554776158140153273399075941570513763627273380006766563525) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-96887706720358554776158140153273399075941570513763627273380006766563525 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110826926547436419989866951846037499501751777650595176225294290647602228263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH3)) = N3.frac (110826926547436419989866951846037499501751777650595176225294290647602228263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110826926547436419989866951846037499501751777650595176225294290647602228263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110826926547436419989866951846037499501751777650595176225294290647602228263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH3)) = q11EdgeS004G026082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P06AtanDown ^ 2) 2 3 q11EdgeS004G026082P06AtanH3 q11EdgeS004G026082P06AtanH2 q11EdgeS004G026082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_972d12ead8f5a433 : q11EdgeS004G026082P06AtanH1 = N3.frac (44691682157711933087526861020895011845583479576662558167293273442438838963350153868307803601345661) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanH1_exact : hsum (-q11EdgeS004G026082P06AtanDown ^ 2) 1 5 = q11EdgeS004G026082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge8 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (-7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P06AtanH1 = N3.frac (44691682157711933087526861020895011845583479576662558167293273442438838963350153868307803601345661) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_972d12ead8f5a433
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P06AtanH2 = N3.frac (110826926547436419989866951846037499501751777650595176225294290647602228263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_773bb4e94f61734a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-7400981049355520731225 : Int) * (110826926547436419989866951846037499501751777650595176225294290647602228263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-164045596627178642768594808665582561073315392827150001594600321827775278043297682174400224322435 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH2) = N3.frac (-164045596627178642768594808665582561073315392827150001594600321827775278043297682174400224322435) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-164045596627178642768594808665582561073315392827150001594600321827775278043297682174400224322435 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44691682157711933087526861020895011845583479576662558167293273442438838963350153868307803601345661 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH2)) = N3.frac (44691682157711933087526861020895011845583479576662558167293273442438838963350153868307803601345661) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44691682157711933087526861020895011845583479576662558167293273442438838963350153868307803601345661 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44691682157711933087526861020895011845583479576662558167293273442438838963350153868307803601345661 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH2)) = q11EdgeS004G026082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P06AtanDown ^ 2) 1 4 q11EdgeS004G026082P06AtanH2 q11EdgeS004G026082P06AtanH1 q11EdgeS004G026082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_364197b077239753 : q11EdgeS004G026082P06AtanH0 = N3.frac (162350980026762194882820580447271461485526693556931426297221666847563420147098398238361486892817333139812797347490391117963) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanH0_exact : hsum (-q11EdgeS004G026082P06AtanDown ^ 2) 0 6 = q11EdgeS004G026082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge8 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (-7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P06AtanH0 = N3.frac (162350980026762194882820580447271461485526693556931426297221666847563420147098398238361486892817333139812797347490391117963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_364197b077239753
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P06AtanH1 = N3.frac (44691682157711933087526861020895011845583479576662558167293273442438838963350153868307803601345661) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_972d12ead8f5a433
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-7400981049355520731225 : Int) * (44691682157711933087526861020895011845583479576662558167293273442438838963350153868307803601345661 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-330762292713046265502327388918286597244771391309655011109872614497380039962597023306170363831350240649102486792700964725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH1) = N3.frac (-330762292713046265502327388918286597244771391309655011109872614497380039962597023306170363831350240649102486792700964725) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-330762292713046265502327388918286597244771391309655011109872614497380039962597023306170363831350240649102486792700964725 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162350980026762194882820580447271461485526693556931426297221666847563420147098398238361486892817333139812797347490391117963 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH1)) = N3.frac (162350980026762194882820580447271461485526693556931426297221666847563420147098398238361486892817333139812797347490391117963) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162350980026762194882820580447271461485526693556931426297221666847563420147098398238361486892817333139812797347490391117963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162350980026762194882820580447271461485526693556931426297221666847563420147098398238361486892817333139812797347490391117963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P06AtanDown ^ 2)) * q11EdgeS004G026082P06AtanH1)) = q11EdgeS004G026082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P06AtanDown ^ 2) 0 5 q11EdgeS004G026082P06AtanH1 q11EdgeS004G026082P06AtanH0 q11EdgeS004G026082P06AtanH1_exact hBridge33
theorem q11EdgeS004G026082P06AtanP0_exact : (q11EdgeS004G026082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b004e302423e7e7 : q11EdgeS004G026082P06AtanP1 = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanP1_exact : (q11EdgeS004G026082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G026082P06AtanP1 = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b004e302423e7e7
  have hBridge2 : q11EdgeS004G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge10 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7400981049355520731225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P06AtanP0 * (q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7400981049355520731225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7400981049355520731225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P06AtanP0 * (q11EdgeS004G026082P06AtanDown ^ 2)) = q11EdgeS004G026082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06AtanDown ^ 2) 0 q11EdgeS004G026082P06AtanP0 q11EdgeS004G026082P06AtanP1 q11EdgeS004G026082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f82184ebbbded871 : q11EdgeS004G026082P06AtanP2 = N3.frac (54774520492919544789772090100380758690000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanP2_exact : (q11EdgeS004G026082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G026082P06AtanP2 = N3.frac (54774520492919544789772090100380758690000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f82184ebbbded871
  have hBridge2 : q11EdgeS004G026082P06AtanP1 = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b004e302423e7e7
  have hBridge3 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge10 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7400981049355520731225 : Int) * (7400981049355520731225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (54774520492919544789772090100380758690000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P06AtanP1 * (q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (54774520492919544789772090100380758690000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54774520492919544789772090100380758690000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (54774520492919544789772090100380758690000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P06AtanP1 * (q11EdgeS004G026082P06AtanDown ^ 2)) = q11EdgeS004G026082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06AtanDown ^ 2) 1 q11EdgeS004G026082P06AtanP1 q11EdgeS004G026082P06AtanP2 q11EdgeS004G026082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5935559c2613b867 : q11EdgeS004G026082P06AtanP3 = N3.frac (405385188155633167248951431860792415122520642403544920295707015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanP3_exact : (q11EdgeS004G026082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G026082P06AtanP3 = N3.frac (405385188155633167248951431860792415122520642403544920295707015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5935559c2613b867
  have hBridge2 : q11EdgeS004G026082P06AtanP2 = N3.frac (54774520492919544789772090100380758690000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f82184ebbbded871
  have hBridge3 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge10 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54774520492919544789772090100380758690000625 : Int) * (7400981049355520731225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (405385188155633167248951431860792415122520642403544920295707015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P06AtanP2 * (q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (405385188155633167248951431860792415122520642403544920295707015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (405385188155633167248951431860792415122520642403544920295707015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (405385188155633167248951431860792415122520642403544920295707015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P06AtanP2 * (q11EdgeS004G026082P06AtanDown ^ 2)) = q11EdgeS004G026082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06AtanDown ^ 2) 2 q11EdgeS004G026082P06AtanP2 q11EdgeS004G026082P06AtanP3 q11EdgeS004G026082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1bbb1ff2c156b12f : q11EdgeS004G026082P06AtanP4 = N3.frac (3000248095229263171926211925046349405114375969372234052281208130292635992048362500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanP4_exact : (q11EdgeS004G026082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G026082P06AtanP4 = N3.frac (3000248095229263171926211925046349405114375969372234052281208130292635992048362500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1bbb1ff2c156b12f
  have hBridge2 : q11EdgeS004G026082P06AtanP3 = N3.frac (405385188155633167248951431860792415122520642403544920295707015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5935559c2613b867
  have hBridge3 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge10 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (405385188155633167248951431860792415122520642403544920295707015625 : Int) * (7400981049355520731225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3000248095229263171926211925046349405114375969372234052281208130292635992048362500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P06AtanP3 * (q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (3000248095229263171926211925046349405114375969372234052281208130292635992048362500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3000248095229263171926211925046349405114375969372234052281208130292635992048362500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3000248095229263171926211925046349405114375969372234052281208130292635992048362500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P06AtanP3 * (q11EdgeS004G026082P06AtanDown ^ 2)) = q11EdgeS004G026082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06AtanDown ^ 2) 3 q11EdgeS004G026082P06AtanP3 q11EdgeS004G026082P06AtanP4 q11EdgeS004G026082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_390bea9c1b23e4f4 : q11EdgeS004G026082P06AtanP5 = N3.frac (22204779296156774442331844360527010149220713259308015347116481445599381795213298577999057843968369348134765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanP5_exact : (q11EdgeS004G026082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G026082P06AtanP5 = N3.frac (22204779296156774442331844360527010149220713259308015347116481445599381795213298577999057843968369348134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_390bea9c1b23e4f4
  have hBridge2 : q11EdgeS004G026082P06AtanP4 = N3.frac (3000248095229263171926211925046349405114375969372234052281208130292635992048362500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1bbb1ff2c156b12f
  have hBridge3 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge10 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3000248095229263171926211925046349405114375969372234052281208130292635992048362500390625 : Int) * (7400981049355520731225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22204779296156774442331844360527010149220713259308015347116481445599381795213298577999057843968369348134765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P06AtanP4 * (q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (22204779296156774442331844360527010149220713259308015347116481445599381795213298577999057843968369348134765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22204779296156774442331844360527010149220713259308015347116481445599381795213298577999057843968369348134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22204779296156774442331844360527010149220713259308015347116481445599381795213298577999057843968369348134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P06AtanP4 * (q11EdgeS004G026082P06AtanDown ^ 2)) = q11EdgeS004G026082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06AtanDown ^ 2) 4 q11EdgeS004G026082P06AtanP4 q11EdgeS004G026082P06AtanP5 q11EdgeS004G026082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d1175e5c76f60fbf : q11EdgeS004G026082P06AtanP6 = N3.frac (164337150775978105552724920763453134668170616125015588779675474628151522791277858962791860558359178243026590515101389089843994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanP6_exact : (q11EdgeS004G026082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G026082P06AtanP6 = N3.frac (164337150775978105552724920763453134668170616125015588779675474628151522791277858962791860558359178243026590515101389089843994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d1175e5c76f60fbf
  have hBridge2 : q11EdgeS004G026082P06AtanP5 = N3.frac (22204779296156774442331844360527010149220713259308015347116481445599381795213298577999057843968369348134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_390bea9c1b23e4f4
  have hBridge3 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86028954715 : Int) * (86028954715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7400981049355520731225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P06AtanDown ^ 2) = (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanDown) := pow_two q11EdgeS004G026082P06AtanDown
  have hBridge10 : (q11EdgeS004G026082P06AtanDown ^ 2) = N3.frac (7400981049355520731225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22204779296156774442331844360527010149220713259308015347116481445599381795213298577999057843968369348134765625 : Int) * (7400981049355520731225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (164337150775978105552724920763453134668170616125015588779675474628151522791277858962791860558359178243026590515101389089843994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P06AtanP5 * (q11EdgeS004G026082P06AtanDown ^ 2)) = N3.frac (164337150775978105552724920763453134668170616125015588779675474628151522791277858962791860558359178243026590515101389089843994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164337150775978105552724920763453134668170616125015588779675474628151522791277858962791860558359178243026590515101389089843994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (164337150775978105552724920763453134668170616125015588779675474628151522791277858962791860558359178243026590515101389089843994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P06AtanP5 * (q11EdgeS004G026082P06AtanDown ^ 2)) = q11EdgeS004G026082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P06AtanDown ^ 2) 5 q11EdgeS004G026082P06AtanP5 q11EdgeS004G026082P06AtanP6 q11EdgeS004G026082P06AtanP5_exact hBridge19
def q11EdgeS004G026082P06AtanSeries : QI := ⟨((219504064356822675968856110934159397813218110644764400652281662907173004698139765761643508410024937292277206619960013954765567135216451793290146767656698013835 : Rat) / (819 * 2 ^ 520)), ((219504064359381169388480973013852531729062618444364126029781574869199744514276362069468010963702505205094291699561243728779314687114454802160314531059366074229 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS004G026082P06AtanShifted : QI := ⟨((967250978153918946944778903814241829535696835595461458979439657611582015718340602042215014491614084201468171647822058681970778585912325103468451242468945588684261583309702919 : Rat) / (390529632568359375 * 2 ^ 520)), ((967250978155138931677614671904259443229949610872038243065653601911964354900852708505819456366728004444808317356121741019863764116485604684651107157485383131616413885377083641 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G026082P06AtanPositive : QI := ⟨((1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919 : Rat) / (390529632568359375 * 2 ^ 520)), ((1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G026082P06AtanValue : QI := ⟨((933717832751 : Rat) / 1099511627776), ((933717832753 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fcf3d446e6738571 : q11EdgeS004G026082P06AtanSeries.lo = N3.frac (219504064356822675968856110934159397813218110644764400652281662907173004698139765761643508410024937292277206619960013954765567135216451793290146767656698013835) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c56208613fe17b79 : q11EdgeS004G026082P06AtanSeries.hi = N3.frac (219504064359381169388480973013852531729062618444364126029781574869199744514276362069468010963702505205094291699561243728779314687114454802160314531059366074229) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanSeries_exact : atser q11EdgeS004G026082P06AtanRatio = q11EdgeS004G026082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082P06AtanRatio q11EdgeS004G026082P06AtanDown q11EdgeS004G026082P06AtanUp q11EdgeS004G026082P06AtanH0 q11EdgeS004G026082P06AtanP6 q11EdgeS004G026082P06AtanSeries
    q11EdgeS004G026082P06AtanDown_exact q11EdgeS004G026082P06AtanUp_exact q11EdgeS004G026082P06AtanH0_exact q11EdgeS004G026082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P06AtanDown = N3.frac (86028954715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P06AtanUp = N3.frac (21507238679) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G026082P06AtanH0 = N3.frac (162350980026762194882820580447271461485526693556931426297221666847563420147098398238361486892817333139812797347490391117963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_364197b077239753
  have hBridge7 : q11EdgeS004G026082P06AtanP6 = N3.frac (164337150775978105552724920763453134668170616125015588779675474628151522791277858962791860558359178243026590515101389089843994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d1175e5c76f60fbf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86028954715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86028954715 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G026082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (86028954715 : Int) * (162350980026762194882820580447271461485526693556931426297221666847563420147098398238361486892817333139812797347490391117963 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (13966885108658194351648176446768331005450242547932935947284042907545850279925246740697036131702248411452023906584722976384877150045545 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanH0) = N3.frac (13966885108658194351648176446768331005450242547932935947284042907545850279925246740697036131702248411452023906584722976384877150045545) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86028954715 : Int) * (164337150775978105552724920763453134668170616125015588779675474628151522791277858962791860558359178243026590515101389089843994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14137753302098747552426862253211072949392846486512614865795763519181378818369133325692177841945676359773947819964505925643784038338553466796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanP6) = N3.frac (14137753302098747552426862253211072949392846486512614865795763519181378818369133325692177841945676359773947819964505925643784038338553466796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14137753302098747552426862253211072949392846486512614865795763519181378818369133325692177841945676359773947819964505925643784038338553466796875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14137753302098747552426862253211072949392846486512614865795763519181378818369133325692177841945676359773947819964505925643784038338553466796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanP6) / (13 : Rat)) = N3.frac (14137753302098747552426862253211072949392846486512614865795763519181378818369133325692177841945676359773947819964505925643784038338553466796875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((13966885108658194351648176446768331005450242547932935947284042907545850279925246740697036131702248411452023906584722976384877150045545 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14137753302098747552426862253211072949392846486512614865795763519181378818369133325692177841945676359773947819964505925643784038338553466796875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (219504064356822675968856110934159397813218110644764400652281662907173004698139765761643508410024937292277206619960013954765567135216451793290146767656698013835 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanH0) - ((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanP6) / (13 : Rat))) = N3.frac (219504064356822675968856110934159397813218110644764400652281662907173004698139765761643508410024937292277206619960013954765567135216451793290146767656698013835) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((13966885108658194351648176446768331005450242547932935947284042907545850279925246740697036131702248411452023906584722976384877150045545 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14137753302098747552426862253211072949392846486512614865795763519181378818369133325692177841945676359773947819964505925643784038338553466796875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (219504064356824457325772175376351003597862015239956024150938963496646094964343182615374622920823974506685291775181345472190882662963082910078977425393514420085 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanH0) + ((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanP6) / (13 : Rat))) = N3.frac (219504064356824457325772175376351003597862015239956024150938963496646094964343182615374622920823974506685291775181345472190882662963082910078977425393514420085) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21507238679 : Int) * 1099511627776 - (86028954715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G026082P06AtanUp - q11EdgeS004G026082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((219504064356824457325772175376351003597862015239956024150938963496646094964343182615374622920823974506685291775181345472190882662963082910078977425393514420085 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (219504064359381169388480973013852531729062618444364126029781574869199744514276362069468010963702505205094291699561243728779314687114454802160314531059366074229 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanH0) + ((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P06AtanUp - q11EdgeS004G026082P06AtanDown)) = N3.frac (219504064359381169388480973013852531729062618444364126029781574869199744514276362069468010963702505205094291699561243728779314687114454802160314531059366074229) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G026082P06AtanSeries.lo = N3.frac (219504064356822675968856110934159397813218110644764400652281662907173004698139765761643508410024937292277206619960013954765567135216451793290146767656698013835) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcf3d446e6738571
  have hBridge52 : q11EdgeS004G026082P06AtanSeries.hi = N3.frac (219504064359381169388480973013852531729062618444364126029781574869199744514276362069468010963702505205094291699561243728779314687114454802160314531059366074229) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c56208613fe17b79
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (219504064356822675968856110934159397813218110644764400652281662907173004698139765761643508410024937292277206619960013954765567135216451793290146767656698013835 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (219504064356822675968856110934159397813218110644764400652281662907173004698139765761643508410024937292277206619960013954765567135216451793290146767656698013835 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanH0) - ((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanP6) / (13 : Rat))) = q11EdgeS004G026082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (219504064359381169388480973013852531729062618444364126029781574869199744514276362069468010963702505205094291699561243728779314687114454802160314531059366074229 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (219504064359381169388480973013852531729062618444364126029781574869199744514276362069468010963702505205094291699561243728779314687114454802160314531059366074229 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanH0) + ((q11EdgeS004G026082P06AtanDown * q11EdgeS004G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P06AtanUp - q11EdgeS004G026082P06AtanDown)) = q11EdgeS004G026082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e7b172b2297e574d : q11EdgeS004G026082P06AtanShifted.lo = N3.frac (967250978153918946944778903814241829535696835595461458979439657611582015718340602042215014491614084201468171647822058681970778585912325103468451242468945588684261583309702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80b58b82d45bcb1f : q11EdgeS004G026082P06AtanShifted.hi = N3.frac (967250978155138931677614671904259443229949610872038243065653601911964354900852708505819456366728004444808317356121741019863764116485604684651107157485383131616413885377083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanShifted_exact : atanS q11EdgeS004G026082P06AtanReduced = q11EdgeS004G026082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082P06AtanReduced q11EdgeS004G026082P06AtanRatio q11EdgeS004G026082P06AtanIndex q11EdgeS004G026082P06AtanSeries q11EdgeS004G026082P06AtanShifted
    q11EdgeS004G026082P06AtanIndex_exact q11EdgeS004G026082P06AtanRatio_exact q11EdgeS004G026082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082P06AtanSeries.lo = N3.frac (219504064356822675968856110934159397813218110644764400652281662907173004698139765761643508410024937292277206619960013954765567135216451793290146767656698013835) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcf3d446e6738571
  have hBridge9 : q11EdgeS004G026082P06AtanSeries.hi = N3.frac (219504064359381169388480973013852531729062618444364126029781574869199744514276362069468010963702505205094291699561243728779314687114454802160314531059366074229) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c56208613fe17b79
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (219504064356822675968856110934159397813218110644764400652281662907173004698139765761643508410024937292277206619960013954765567135216451793290146767656698013835 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (967250978153918946944778903814241829535696835595461458979439657611582015718340602042215014491614084201468171647822058681970778585912325103468451242468945588684261583309702919 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G026082P06AtanSeries.lo) = N3.frac (967250978153918946944778903814241829535696835595461458979439657611582015718340602042215014491614084201468171647822058681970778585912325103468451242468945588684261583309702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (219504064359381169388480973013852531729062618444364126029781574869199744514276362069468010963702505205094291699561243728779314687114454802160314531059366074229 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (967250978155138931677614671904259443229949610872038243065653601911964354900852708505819456366728004444808317356121741019863764116485604684651107157485383131616413885377083641 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G026082P06AtanSeries.hi) = N3.frac (967250978155138931677614671904259443229949610872038243065653601911964354900852708505819456366728004444808317356121741019863764116485604684651107157485383131616413885377083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082P06AtanShifted.lo = N3.frac (967250978153918946944778903814241829535696835595461458979439657611582015718340602042215014491614084201468171647822058681970778585912325103468451242468945588684261583309702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7b172b2297e574d
  have hBridge21 : q11EdgeS004G026082P06AtanShifted.hi = N3.frac (967250978155138931677614671904259443229949610872038243065653601911964354900852708505819456366728004444808317356121741019863764116485604684651107157485383131616413885377083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80b58b82d45bcb1f
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (967250978153918946944778903814241829535696835595461458979439657611582015718340602042215014491614084201468171647822058681970778585912325103468451242468945588684261583309702919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (967250978153918946944778903814241829535696835595461458979439657611582015718340602042215014491614084201468171647822058681970778585912325103468451242468945588684261583309702919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G026082P06AtanSeries.lo) = q11EdgeS004G026082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (967250978155138931677614671904259443229949610872038243065653601911964354900852708505819456366728004444808317356121741019863764116485604684651107157485383131616413885377083641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (967250978155138931677614671904259443229949610872038243065653601911964354900852708505819456366728004444808317356121741019863764116485604684651107157485383131616413885377083641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G026082P06AtanSeries.hi) = q11EdgeS004G026082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ed0bd602cdf6c7b2 : q11EdgeS004G026082P06AtanPositive.lo = N3.frac (1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e283566060b4c786 : q11EdgeS004G026082P06AtanPositive.hi = N3.frac (1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P06AtanPositive_exact : atanP q11EdgeS004G026082P06AtanMagnitude = q11EdgeS004G026082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082P06AtanMagnitude q11EdgeS004G026082P06AtanReduced q11EdgeS004G026082P06AtanShifted q11EdgeS004G026082P06AtanPositive
    q11EdgeS004G026082P06AtanReduced_exact q11EdgeS004G026082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P06AtanMagnitude = N3.frac (5864153248025386399281) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (5864153248025386399281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704426156875386399280 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082P06AtanShifted.lo = N3.frac (967250978153918946944778903814241829535696835595461458979439657611582015718340602042215014491614084201468171647822058681970778585912325103468451242468945588684261583309702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7b172b2297e574d
  have hBridge24 : q11EdgeS004G026082P06AtanShifted.hi = N3.frac (967250978155138931677614671904259443229949610872038243065653601911964354900852708505819456366728004444808317356121741019863764116485604684651107157485383131616413885377083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80b58b82d45bcb1f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (967250978155138931677614671904259443229949610872038243065653601911964354900852708505819456366728004444808317356121741019863764116485604684651107157485383131616413885377083641 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P06AtanShifted.hi) = N3.frac (1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (967250978153918946944778903814241829535696835595461458979439657611582015718340602042215014491614084201468171647822058681970778585912325103468451242468945588684261583309702919 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P06AtanShifted.lo) = N3.frac (1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082P06AtanPositive.lo = N3.frac (1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed0bd602cdf6c7b2
  have hBridge46 : q11EdgeS004G026082P06AtanPositive.hi = N3.frac (1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e283566060b4c786
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P06AtanShifted.hi) = q11EdgeS004G026082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P06AtanShifted.lo) = q11EdgeS004G026082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082P06AtanValue_exact : atanI q11EdgeS004G026082P06AtanArgument = q11EdgeS004G026082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082P06AtanArgument q11EdgeS004G026082P06AtanMagnitude q11EdgeS004G026082P06AtanPositive q11EdgeS004G026082P06AtanValue
    q11EdgeS004G026082P06AtanMagnitude_exact q11EdgeS004G026082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P06AtanArgument = N3.frac (5864153248025386399281) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (5864153248025386399281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5864153248025386399281 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P06AtanPositive.lo = N3.frac (1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed0bd602cdf6c7b2
  have hBridge10 : q11EdgeS004G026082P06AtanPositive.hi = N3.frac (1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e283566060b4c786
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (933717832751 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 741258716147877510574559456129289753217965055403548484425491155858533137762030208033735128079674447056451177163702076945042390059566278714382820011805228667547149929906438144 rfl
  have hInt13 : (1138328383523088061956291566992594961945453372212682353105962973240091750025029259913144720696898118417616848643683085744702528198035494897812872113297793608700396999363462919 : Int) * 1099511627776 < ((933717832751 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 599194737785592585195841724721612099614749862451086546867916659376833651865684022190963974727783305296836919986533772133232076495973789740955212036044243332452850070093561855 rfl
  have hBridge14 : (rdn q11EdgeS004G026082P06AtanPositive.lo) = N3.frac (933717832751) 1099511627776 := root129_rdn_cert (933717832751 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((933717832753 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 742192669045752059396418879801067696329356898061863951613406039368635306696836721239417309046366969522940504585470446297516796472726894356582415480520366107055716003559243775 rfl
  have hInt17 : (1138328383524308046695829602352279926118558153393513646456340492129747264364008405452925996520150609812080489866020056844361954214359953724386900361091931493909239461670091001 : Int) * 1099511627776 ≤ (933717832753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 598260784887718036373982301049834156503358019792771079680001775866731482930877508985281793761090782830347592564765402780757670082813174098755616567329105892944283996440756224 rfl
  have hBridge18 : (rup q11EdgeS004G026082P06AtanPositive.hi) = N3.frac (933717832753) 1099511627776 := root129_rup_cert (933717832753 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082P06AtanValue.lo = N3.frac (933717832751) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G026082P06AtanValue.hi = N3.frac (933717832753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (933717832751 : Int) * 1099511627776 = (933717832751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082P06AtanPositive.lo) = q11EdgeS004G026082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (933717832753 : Int) * 1099511627776 = (933717832753 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082P06AtanPositive.hi) = q11EdgeS004G026082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082P06 : EV := ⟨⟨((9019968005 : Rat) / 1099511627776), ((9019968009 : Rat) / 1099511627776)⟩, ⟨((71802083365 : Rat) / 274877906944), ((287208333461 : Rat) / 1099511627776)⟩, ⟨((933717832751 : Rat) / 1099511627776), ((933717832753 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G026082P06AtU_exact : edge q11EdgeS004G026082P06U q11EdgeS004G026082Y = q11EdgeS004G026082P06 := by
  refine q11Edge082_exact q11EdgeS004G026082P06U q11EdgeS004G026082Y q11EdgeS004G026082P06LogArgument q11EdgeS004G026082P06AtanArgument q11EdgeS004G026082P06LogValue q11EdgeS004G026082P06AtanValue q11EdgeS004G026082P06
    q11EdgeS004G026082P06LogArgument_exact q11EdgeS004G026082P06AtanArgument_exact q11EdgeS004G026082P06LogValue_exact q11EdgeS004G026082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P06U = N3.frac (5864153248025386399281) (6015342333485144845000) := rfl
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
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (5864153248025386399281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5864153248025386399281 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082P06LogValue.lo = N3.frac (71802083365) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G026082P06LogValue.hi = N3.frac (287208333461) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (71802083365 : Int) * (274877906944 : Int) = (71802083365 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.lo) = N3.frac (71802083365) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (287208333461 : Int) * (1099511627776 : Int) = (287208333461 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.hi) = N3.frac (287208333461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082P06AtanValue.lo = N3.frac (933717832751) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G026082P06AtanValue.hi = N3.frac (933717832753) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((71802083365 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-203075823579 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.lo) - (1 : Rat)) = N3.frac (-203075823579) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1653484710180033459910271303680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5864153248025386399281 : Int) * (-203075823579 : Int) * (1653484710180033459910271303680000 : Int) = (-1190867750436223198533694408446699 : Int) * 6015342333485144845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1190867750436223198533694408446699) (1653484710180033459910271303680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (933717832751 : Int) * (10334279438625209124439195648 : Int) = (7527701870523749112896328125 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082P06AtanValue.lo) = N3.frac (7527701870523749112896328125) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1653484710180033459910271303680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1653484710180033459910271303680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1190867750436223198533694408446699 : Int) * 10334279438625209124439195648 + (7527701870523749112896328125 : Int) * 1653484710180033459910271303680000) * (1653484710180033459910271303680000 : Int) = (13564548847576659529718091553301 : Int) * 1653484710180033459910271303680000 * 10334279438625209124439195648 := rfl
  have hBridge57 : ((q11EdgeS004G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P06AtanValue.lo)) = N3.frac (13564548847576659529718091553301) (1653484710180033459910271303680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((287208333461 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-812303294315 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.hi) - (1 : Rat)) = N3.frac (-812303294315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1322787768144026767928217042944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5864153248025386399281 : Int) * (-812303294315 : Int) * (1322787768144026767928217042944000 : Int) = (-952694200347805728177350449477503 : Int) * 6015342333485144845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.hi) - (1 : Rat))) = N3.frac (-952694200347805728177350449477503) (1322787768144026767928217042944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (933717832753 : Int) * (10334279438625209124439195648 : Int) = (7527701870539873260056171875 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082P06AtanValue.hi) = N3.frac (7527701870539873260056171875) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1322787768144026767928217042944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1322787768144026767928217042944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-952694200347805728177350449477503 : Int) * 10334279438625209124439195648 + (7527701870539873260056171875 : Int) * 1322787768144026767928217042944000) * (1322787768144026767928217042944000 : Int) = (10851639081298049109839550522497 : Int) * 1322787768144026767928217042944000 * 10334279438625209124439195648 := rfl
  have hBridge77 : ((q11EdgeS004G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P06AtanValue.hi)) = N3.frac (10851639081298049109839550522497) (1322787768144026767928217042944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1653484710180033459910271303680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (9019968005 : Int) * 1653484710180033459910271303680000 ≤ (13564548847576659529718091553301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 865478234244784160102940017688576 rfl
  have hInt80 : (13564548847576659529718091553301 : Int) * 1099511627776 < ((9019968005 : Int)+1) * 1653484710180033459910271303680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788006475935249299807331285991423 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P06AtanValue.lo))) = N3.frac (9019968005) 1099511627776 := root129_rdn_cert (9019968005 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1322787768144026767928217042944000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((9019968009 : Int)-1) * 1322787768144026767928217042944000 < (10851639081298049109839550522497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282832192764713845339625642524671 rfl
  have hInt84 : (10851639081298049109839550522497 : Int) * 1099511627776 ≤ (9019968009 : Int) * 1322787768144026767928217042944000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1039955575379312922588591400419328 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P06AtanValue.hi))) = N3.frac (9019968009) 1099511627776 := root129_rup_cert (9019968009 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082P06.g.lo = N3.frac (9019968005) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9019968005 : Int) * 1099511627776 = (9019968005 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P06AtanValue.lo))) = q11EdgeS004G026082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082P06.g.hi = N3.frac (9019968009) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9019968009 : Int) * 1099511627776 = (9019968009 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P06AtanValue.hi))) = q11EdgeS004G026082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082P06.l.lo = N3.frac (71802083365) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (71802083365 : Int) * 274877906944 = (71802083365 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.lo) = q11EdgeS004G026082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082P06.l.hi = N3.frac (287208333461) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (287208333461 : Int) * 1099511627776 = (287208333461 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P06LogValue.hi) = q11EdgeS004G026082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082P06.a.lo = N3.frac (933717832751) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (933717832751 : Int) * 1099511627776 = (933717832751 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G026082P06AtanValue.lo = q11EdgeS004G026082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082P06.a.hi = N3.frac (933717832753) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (933717832753 : Int) * 1099511627776 = (933717832753 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G026082P06AtanValue.hi = q11EdgeS004G026082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082P06_exact : edge (q11EdgeS004G026082X - pinnedEdge 6) q11EdgeS004G026082Y = q11EdgeS004G026082P06 := by
  rw [q11EdgeS004G026082P06U_exact]
  exact q11EdgeS004G026082P06AtU_exact

end Li2Lean.P0.Q11Data
end
