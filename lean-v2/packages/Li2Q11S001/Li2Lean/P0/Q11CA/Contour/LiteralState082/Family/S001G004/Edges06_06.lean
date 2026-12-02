/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082P06U : Rat := ((439080955035635405361 : Rat) / 312864323564914445000)
def q11EdgeS001G004082P06LogArgument : Rat := ((193389131702120630956866131625242787540321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082P06AtanArgument : Rat := ((146360318345211801787 : Rat) / 8144845862500000000)
theorem q11EdgeS001G004082P06U_exact : q11EdgeS001G004082X - pinnedEdge 6 = q11EdgeS001G004082P06U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 32 - (32 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (439080955035635405361 : Int) * 312864323564914445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G004082X - pinnedEdge 6) = N3.frac (439080955035635405361) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082P06U = N3.frac (439080955035635405361) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (439080955035635405361 : Int) * 312864323564914445000 = (439080955035635405361 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X - pinnedEdge 6) = q11EdgeS001G004082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082P06LogArgument_exact : q11EdgeS001G004082P06U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082P06LogArgument := by
  have hBridge1 : q11EdgeS001G004082P06U = N3.frac (439080955035635405361) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (439080955035635405361 : Int) * (439080955035635405361 : Int) * (97884084959731480094819800169658025000000 : Int) = (192792085075005680636709881625242787540321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082P06U * q11EdgeS001G004082P06U) = N3.frac (192792085075005680636709881625242787540321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06U ^ 2) = (q11EdgeS001G004082P06U * q11EdgeS001G004082P06U) := pow_two q11EdgeS001G004082P06U
  have hBridge8 : (q11EdgeS001G004082P06U ^ 2) = N3.frac (192792085075005680636709881625242787540321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((192792085075005680636709881625242787540321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (193389131702120630956866131625242787540321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082P06U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (193389131702120630956866131625242787540321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082P06LogArgument = N3.frac (193389131702120630956866131625242787540321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193389131702120630956866131625242787540321 : Int) * 97884084959731480094819800169658025000000 = (193389131702120630956866131625242787540321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082P06U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082P06AtanArgument_exact : q11EdgeS001G004082P06U / q11EdgeS001G004082Y = q11EdgeS001G004082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G004082P06U = N3.frac (439080955035635405361) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (439080955035635405361 : Int) * 62572864712982889 * (8144845862500000000 : Int) = (146360318345211801787 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082P06U / q11EdgeS001G004082Y) = N3.frac (146360318345211801787) (8144845862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082P06AtanArgument = N3.frac (146360318345211801787) (8144845862500000000) := rfl
  have hInt10 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (146360318345211801787 : Int) * 8144845862500000000 = (146360318345211801787 : Int) * 8144845862500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082P06U / q11EdgeS001G004082Y) = q11EdgeS001G004082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082P06LogK : Int := 1
def q11EdgeS001G004082P06LogDown : Rat := ((1086150006303 : Rat) / 1099511627776)
def q11EdgeS001G004082P06LogUp : Rat := ((33942187697 : Rat) / 34359738368)
def q11EdgeS001G004082P06LogY : Rat := ((-13361621473 : Rat) / 2185661634079)
theorem q11EdgeS001G004082P06LogK_exact : logRed q11EdgeS001G004082P06LogArgument = q11EdgeS001G004082P06LogK := by
  have hBridge1 : q11EdgeS001G004082P06LogArgument = N3.frac (193389131702120630956866131625242787540321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7581946737643161828161577308399566045919 : Int) * 193389131702120630956866131625242787540321 + (14979616929634110426213350114811406536070 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082P06LogArgument.num = (193389131702120630956866131625242787540321 : Int) ∧ q11EdgeS001G004082P06LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (-7581946737643161828161577308399566045919) (14979616929634110426213350114811406536070) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193389131702120630956866131625242787540321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193389131702120630956866131625242787540321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193389131702120630956866131625242787540321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195768169919462960189639600339316050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193389131702120630956866131625242787540321 : Int) * 1 * (195768169919462960189639600339316050000000 : Int) = (193389131702120630956866131625242787540321 : Int) * 97884084959731480094819800169658025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082P06LogArgument / pow2z (1 : Int)) = N3.frac (193389131702120630956866131625242787540321) (195768169919462960189639600339316050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195768169919462960189639600339316050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195768169919462960189639600339316049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193389131702120630956866131625242787540321 : Int) * 3 ≤ (4 : Int) * 195768169919462960189639600339316050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202905284571489947887960006481535837379037 rfl
  have hBridge42 : (q11EdgeS001G004082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195768169919462960189639600339316050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195768169919462960189639600339316049999999 rfl
  have hInt45 : (2 : Int) * 195768169919462960189639600339316050000000 ≤ (193389131702120630956866131625242787540321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188631055267435972491319194197096262620963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G004082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G004082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193389131702120630956866131625242787540321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G004082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G004082P06LogDown_exact : rdn (q11EdgeS001G004082P06LogArgument / pow2z q11EdgeS001G004082P06LogK) = q11EdgeS001G004082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P06LogArgument = N3.frac (193389131702120630956866131625242787540321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195768169919462960189639600339316050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193389131702120630956866131625242787540321 : Int) * 1 * (195768169919462960189639600339316050000000 : Int) = (193389131702120630956866131625242787540321 : Int) * 97884084959731480094819800169658025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P06LogArgument / pow2z q11EdgeS001G004082P06LogK) = N3.frac (193389131702120630956866131625242787540321) (195768169919462960189639600339316050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195768169919462960189639600339316050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086150006303 : Int) * 195768169919462960189639600339316050000000 ≤ (193389131702120630956866131625242787540321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34431282143966843148441093453010793556096 rfl
  have hInt18 : (193389131702120630956866131625242787540321 : Int) * 1099511627776 < ((1086150006303 : Int)+1) * 195768169919462960189639600339316050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161336887775496117041198506886305256443903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082P06LogArgument / pow2z q11EdgeS001G004082P06LogK)) = N3.frac (1086150006303) 1099511627776 := root129_rdn_cert (1086150006303 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P06LogDown = N3.frac (1086150006303) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086150006303 : Int) * 1099511627776 = (1086150006303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082P06LogArgument / pow2z q11EdgeS001G004082P06LogK)) = q11EdgeS001G004082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P06LogUp_exact : rup (q11EdgeS001G004082P06LogArgument / pow2z q11EdgeS001G004082P06LogK) = q11EdgeS001G004082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P06LogArgument = N3.frac (193389131702120630956866131625242787540321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195768169919462960189639600339316050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193389131702120630956866131625242787540321 : Int) * 1 * (195768169919462960189639600339316050000000 : Int) = (193389131702120630956866131625242787540321 : Int) * 97884084959731480094819800169658025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P06LogArgument / pow2z q11EdgeS001G004082P06LogK) = N3.frac (193389131702120630956866131625242787540321) (195768169919462960189639600339316050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195768169919462960189639600339316050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086150006304 : Int)-1) * 195768169919462960189639600339316050000000 < (193389131702120630956866131625242787540321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34431282143966843148441093453010793556095 rfl
  have hInt18 : (193389131702120630956866131625242787540321 : Int) * 1099511627776 ≤ (1086150006304 : Int) * 195768169919462960189639600339316050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161336887775496117041198506886305256443904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082P06LogArgument / pow2z q11EdgeS001G004082P06LogK)) = N3.frac (1086150006304) 1099511627776 := root129_rup_cert (1086150006304 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P06LogUp = N3.frac (33942187697) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086150006304 : Int) * 34359738368 = (33942187697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082P06LogArgument / pow2z q11EdgeS001G004082P06LogK)) = q11EdgeS001G004082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P06LogY_exact : logCoordinate q11EdgeS001G004082P06LogDown = q11EdgeS001G004082P06LogY := by
  have hBridge1 : q11EdgeS001G004082P06LogDown = N3.frac (1086150006303) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086150006303 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13361621473 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082P06LogDown - (1 : Rat)) = N3.frac (-13361621473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086150006303 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185661634079 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082P06LogDown + (1 : Rat)) = N3.frac (2185661634079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13361621473 : Int) * 1099511627776 * (2185661634079 : Int) = (-13361621473 : Int) * 1099511627776 * (2185661634079 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082P06LogDown - (1 : Rat)) / (q11EdgeS001G004082P06LogDown + (1 : Rat))) = N3.frac (-13361621473) (2185661634079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082P06LogDown = ((q11EdgeS001G004082P06LogDown - (1 : Rat)) / (q11EdgeS001G004082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082P06LogDown = N3.frac (-13361621473) (2185661634079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt23 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13361621473 : Int) * 2185661634079 = (-13361621473 : Int) * 2185661634079 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082P06LogDown = q11EdgeS001G004082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082P06LogH0 : Rat := ((1231515547085620567069202364840526831796899625833103915244631052374548870180990774475121996702507588940592008935837032547534644 : Rat) / 1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495)
def q11EdgeS001G004082P06LogH1 : Rat := ((85932434260616237402304278117311369749732307575620698434496742364740166101877928748479202085343174981 : Rat) / 257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695)
def q11EdgeS001G004082P06LogH2 : Rat := ((10793054297649894083988782404148184462224931853088994866747443205099797081504 : Rat) / 53963830900120336014728399113272346006208893376453278032101685379048609502895)
def q11EdgeS001G004082P06LogH3 : Rat := ((322761328600573027173190719643878842353237893202265 : Rat) / 2259263627002072122372359454184457321991965907554019)
def q11EdgeS001G004082P06LogH4 : Rat := ((52549891361889219048168212 : Rat) / 472934561089803564923645859)
def q11EdgeS001G004082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P06LogP1 : Rat := ((178532928387734689729 : Rat) / 4777116778684884494178241)
def q11EdgeS001G004082P06LogP2 : Rat := ((31874006518700003039317982643243898093441 : Rat) / 22820844717192647700730903577620781030221877854081)
def q11EdgeS001G004082P06LogP3 : Rat := ((5690559723233256324166607679232827532704019450580840784967489 : Rat) / 109017840202263305080259392148024941426684633083743996024447849250603251521)
def q11EdgeS001G004082P06LogP4 : Rat := ((1015952291554130287200172382345788166142473490025510388104207546569110154767220481 : Rat) / 520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561)
def q11EdgeS001G004082P06LogP5 : Rat := ((181380937713388497212534951640929568553325189125845025746309589035130875873519275208789771420269139649 : Rat) / 2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201)
def q11EdgeS001G004082P06LogP6 : Rat := ((32382469963684554815929466914733381359665715830956250517673801917601975304217924505190057248492431764803748795478786965121 : Rat) / 11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441)
theorem q11EdgeS001G004082P06LogH6_exact : hsum (q11EdgeS001G004082P06LogY ^ 2) 6 0 = q11EdgeS001G004082P06LogH6 := by
  have hBridge1 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt2 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge6 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge8 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082P06LogH5_exact : hsum (q11EdgeS001G004082P06LogY ^ 2) 5 1 = q11EdgeS001G004082P06LogH5 := by
  have hBridge1 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt2 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge6 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge8 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (178532928387734689729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4777116778684884494178241 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH6)) = q11EdgeS001G004082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 5 0 q11EdgeS001G004082P06LogH6 q11EdgeS001G004082P06LogH5 q11EdgeS001G004082P06LogH6_exact hBridge32
theorem q11EdgeS001G004082P06LogH4_exact : hsum (q11EdgeS001G004082P06LogY ^ 2) 4 2 = q11EdgeS001G004082P06LogH4 := by
  have hBridge1 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt2 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge6 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge8 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P06LogH4 = N3.frac (52549891361889219048168212) (472934561089803564923645859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52548284565533729435960651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (178532928387734689729 : Int) * (1 : Int) * (52548284565533729435960651 : Int) = (178532928387734689729 : Int) * 4777116778684884494178241 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH5) = N3.frac (178532928387734689729) (52548284565533729435960651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52548284565533729435960651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472934561089803564923645859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52548284565533729435960651 + (178532928387734689729 : Int) * 9) * (472934561089803564923645859 : Int) = (52549891361889219048168212 : Int) * 9 * 52548284565533729435960651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH5)) = N3.frac (52549891361889219048168212) (472934561089803564923645859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472934561089803564923645859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472934561089803564923645859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52549891361889219048168212 : Int) * 472934561089803564923645859 = (52549891361889219048168212 : Int) * 472934561089803564923645859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH5)) = q11EdgeS001G004082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 4 1 q11EdgeS001G004082P06LogH5 q11EdgeS001G004082P06LogH4 q11EdgeS001G004082P06LogH5_exact hBridge32
theorem q11EdgeS001G004082P06LogH3_exact : hsum (q11EdgeS001G004082P06LogY ^ 2) 3 3 = q11EdgeS001G004082P06LogH3 := by
  have hBridge1 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt2 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge6 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge8 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P06LogH3 = N3.frac (322761328600573027173190719643878842353237893202265) (2259263627002072122372359454184457321991965907554019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P06LogH4 = N3.frac (52549891361889219048168212) (472934561089803564923645859) := rfl
  have hInt19 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472934561089803564923645859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2259263627002072122372359454184457321991965907554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (178532928387734689729 : Int) * (52549891361889219048168212 : Int) * (2259263627002072122372359454184457321991965907554019 : Int) = (9381885991295405710797617527796354385620694548 : Int) * 4777116778684884494178241 * 472934561089803564923645859 := rfl
  have hBridge23 : ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH4) = N3.frac (9381885991295405710797617527796354385620694548) (2259263627002072122372359454184457321991965907554019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2259263627002072122372359454184457321991965907554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2259263627002072122372359454184457321991965907554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2259263627002072122372359454184457321991965907554019 + (9381885991295405710797617527796354385620694548 : Int) * 7) * (2259263627002072122372359454184457321991965907554019 : Int) = (322761328600573027173190719643878842353237893202265 : Int) * 7 * 2259263627002072122372359454184457321991965907554019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH4)) = N3.frac (322761328600573027173190719643878842353237893202265) (2259263627002072122372359454184457321991965907554019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2259263627002072122372359454184457321991965907554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2259263627002072122372359454184457321991965907554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (322761328600573027173190719643878842353237893202265 : Int) * 2259263627002072122372359454184457321991965907554019 = (322761328600573027173190719643878842353237893202265 : Int) * 2259263627002072122372359454184457321991965907554019 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH4)) = q11EdgeS001G004082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 3 2 q11EdgeS001G004082P06LogH4 q11EdgeS001G004082P06LogH3 q11EdgeS001G004082P06LogH4_exact hBridge32
theorem q11EdgeS001G004082P06LogH2_exact : hsum (q11EdgeS001G004082P06LogY ^ 2) 2 4 = q11EdgeS001G004082P06LogH2 := by
  have hBridge1 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt2 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge6 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge8 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P06LogH2 = N3.frac (10793054297649894083988782404148184462224931853088994866747443205099797081504) (53963830900120336014728399113272346006208893376453278032101685379048609502895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P06LogH3 = N3.frac (322761328600573027173190719643878842353237893202265) (2259263627002072122372359454184457321991965907554019) := rfl
  have hInt19 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2259263627002072122372359454184457321991965907554019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10792766180024067202945679822654469201241778675290655606420337075809721900579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (178532928387734689729 : Int) * (322761328600573027173190719643878842353237893202265 : Int) * (10792766180024067202945679822654469201241778675290655606420337075809721900579 : Int) = (57623525165376208620516298743052196630635559667852065421225858015036185 : Int) * 4777116778684884494178241 * 2259263627002072122372359454184457321991965907554019 := rfl
  have hBridge23 : ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH3) = N3.frac (57623525165376208620516298743052196630635559667852065421225858015036185) (10792766180024067202945679822654469201241778675290655606420337075809721900579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10792766180024067202945679822654469201241778675290655606420337075809721900579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53963830900120336014728399113272346006208893376453278032101685379048609502895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10792766180024067202945679822654469201241778675290655606420337075809721900579 + (57623525165376208620516298743052196630635559667852065421225858015036185 : Int) * 5) * (53963830900120336014728399113272346006208893376453278032101685379048609502895 : Int) = (10793054297649894083988782404148184462224931853088994866747443205099797081504 : Int) * 5 * 10792766180024067202945679822654469201241778675290655606420337075809721900579 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH3)) = N3.frac (10793054297649894083988782404148184462224931853088994866747443205099797081504) (53963830900120336014728399113272346006208893376453278032101685379048609502895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53963830900120336014728399113272346006208893376453278032101685379048609502895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53963830900120336014728399113272346006208893376453278032101685379048609502895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10793054297649894083988782404148184462224931853088994866747443205099797081504 : Int) * 53963830900120336014728399113272346006208893376453278032101685379048609502895 = (10793054297649894083988782404148184462224931853088994866747443205099797081504 : Int) * 53963830900120336014728399113272346006208893376453278032101685379048609502895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH3)) = q11EdgeS001G004082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 2 3 q11EdgeS001G004082P06LogH3 q11EdgeS001G004082P06LogH2 q11EdgeS001G004082P06LogH3_exact hBridge32
theorem q11EdgeS001G004082P06LogH1_exact : hsum (q11EdgeS001G004082P06LogY ^ 2) 1 5 = q11EdgeS001G004082P06LogH1 := by
  have hBridge1 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt2 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge6 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge8 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P06LogH1 = N3.frac (85932434260616237402304278117311369749732307575620698434496742364740166101877928748479202085343174981) (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P06LogH2 = N3.frac (10793054297649894083988782404148184462224931853088994866747443205099797081504) (53963830900120336014728399113272346006208893376453278032101685379048609502895) := rfl
  have hInt19 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53963830900120336014728399113272346006208893376453278032101685379048609502895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (178532928387734689729 : Int) * (10793054297649894083988782404148184462224931853088994866747443205099797081504 : Int) * (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 : Int) = (1926915590007260669031926938292557930114013463331886771203021306802964895700182895589813164672416 : Int) * 4777116778684884494178241 * 53963830900120336014728399113272346006208893376453278032101685379048609502895 := rfl
  have hBridge23 : ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH2) = N3.frac (1926915590007260669031926938292557930114013463331886771203021306802964895700182895589813164672416) (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 + (1926915590007260669031926938292557930114013463331886771203021306802964895700182895589813164672416 : Int) * 3) * (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 : Int) = (85932434260616237402304278117311369749732307575620698434496742364740166101877928748479202085343174981 : Int) * 3 * 257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH2)) = N3.frac (85932434260616237402304278117311369749732307575620698434496742364740166101877928748479202085343174981) (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85932434260616237402304278117311369749732307575620698434496742364740166101877928748479202085343174981 : Int) * 257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 = (85932434260616237402304278117311369749732307575620698434496742364740166101877928748479202085343174981 : Int) * 257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH2)) = q11EdgeS001G004082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 1 4 q11EdgeS001G004082P06LogH2 q11EdgeS001G004082P06LogH1 q11EdgeS001G004082P06LogH2_exact hBridge32
theorem q11EdgeS001G004082P06LogH0_exact : hsum (q11EdgeS001G004082P06LogY ^ 2) 0 6 = q11EdgeS001G004082P06LogH0 := by
  have hBridge1 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt2 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge6 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge8 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P06LogH0 = N3.frac (1231515547085620567069202364840526831796899625833103915244631052374548870180990774475121996702507588940592008935837032547534644) (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P06LogH1 = N3.frac (85932434260616237402304278117311369749732307575620698434496742364740166101877928748479202085343174981) (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695) := rfl
  have hInt19 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (178532928387734689729 : Int) * (85932434260616237402304278117311369749732307575620698434496742364740166101877928748479202085343174981 : Int) * (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 : Int) = (15341769132034317683474223052731780554575384301268597367556207332928576244428390971256929602924775615344300097745790470149 : Int) * 4777116778684884494178241 * 257791522035078690424905738571119231575406580686472099643176618030300089410946685696750836816535507695 := rfl
  have hBridge23 : ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH1) = N3.frac (15341769132034317683474223052731780554575384301268597367556207332928576244428390971256929602924775615344300097745790470149) (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 + (15341769132034317683474223052731780554575384301268597367556207332928576244428390971256929602924775615344300097745790470149 : Int) * 1) * (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 : Int) = (1231515547085620567069202364840526831796899625833103915244631052374548870180990774475121996702507588940592008935837032547534644 : Int) * 1 * 1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH1)) = N3.frac (1231515547085620567069202364840526831796899625833103915244631052374548870180990774475121996702507588940592008935837032547534644) (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1231515547085620567069202364840526831796899625833103915244631052374548870180990774475121996702507588940592008935837032547534644 : Int) * 1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 = (1231515547085620567069202364840526831796899625833103915244631052374548870180990774475121996702507588940592008935837032547534644 : Int) * 1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P06LogY ^ 2) * q11EdgeS001G004082P06LogH1)) = q11EdgeS001G004082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 0 5 q11EdgeS001G004082P06LogH1 q11EdgeS001G004082P06LogH0 q11EdgeS001G004082P06LogH1_exact hBridge32
theorem q11EdgeS001G004082P06LogP0_exact : (q11EdgeS001G004082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P06LogP0 := by
  have hBridge1 : q11EdgeS001G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082P06LogP1_exact : (q11EdgeS001G004082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P06LogP1 := by
  have hBridge1 : q11EdgeS001G004082P06LogP1 = N3.frac (178532928387734689729) (4777116778684884494178241) := rfl
  have hBridge2 : q11EdgeS001G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt4 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge8 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge10 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (178532928387734689729 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 1 * 4777116778684884494178241 := rfl
  have hBridge15 : (q11EdgeS001G004082P06LogP0 * (q11EdgeS001G004082P06LogY ^ 2)) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178532928387734689729 : Int) * 4777116778684884494178241 = (178532928387734689729 : Int) * 4777116778684884494178241 := rfl
  have hBridge19 : (q11EdgeS001G004082P06LogP0 * (q11EdgeS001G004082P06LogY ^ 2)) = q11EdgeS001G004082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 0 q11EdgeS001G004082P06LogP0 q11EdgeS001G004082P06LogP1 q11EdgeS001G004082P06LogP0_exact hBridge19
theorem q11EdgeS001G004082P06LogP2_exact : (q11EdgeS001G004082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P06LogP2 := by
  have hBridge1 : q11EdgeS001G004082P06LogP2 = N3.frac (31874006518700003039317982643243898093441) (22820844717192647700730903577620781030221877854081) := rfl
  have hBridge2 : q11EdgeS001G004082P06LogP1 = N3.frac (178532928387734689729) (4777116778684884494178241) := rfl
  have hBridge3 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt4 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge8 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge10 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge9.trans hBridge8
  have hInt11 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22820844717192647700730903577620781030221877854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178532928387734689729 : Int) * (178532928387734689729 : Int) * (22820844717192647700730903577620781030221877854081 : Int) = (31874006518700003039317982643243898093441 : Int) * 4777116778684884494178241 * 4777116778684884494178241 := rfl
  have hBridge15 : (q11EdgeS001G004082P06LogP1 * (q11EdgeS001G004082P06LogY ^ 2)) = N3.frac (31874006518700003039317982643243898093441) (22820844717192647700730903577620781030221877854081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22820844717192647700730903577620781030221877854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22820844717192647700730903577620781030221877854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31874006518700003039317982643243898093441 : Int) * 22820844717192647700730903577620781030221877854081 = (31874006518700003039317982643243898093441 : Int) * 22820844717192647700730903577620781030221877854081 := rfl
  have hBridge19 : (q11EdgeS001G004082P06LogP1 * (q11EdgeS001G004082P06LogY ^ 2)) = q11EdgeS001G004082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 1 q11EdgeS001G004082P06LogP1 q11EdgeS001G004082P06LogP2 q11EdgeS001G004082P06LogP1_exact hBridge19
theorem q11EdgeS001G004082P06LogP3_exact : (q11EdgeS001G004082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P06LogP3 := by
  have hBridge1 : q11EdgeS001G004082P06LogP3 = N3.frac (5690559723233256324166607679232827532704019450580840784967489) (109017840202263305080259392148024941426684633083743996024447849250603251521) := rfl
  have hBridge2 : q11EdgeS001G004082P06LogP2 = N3.frac (31874006518700003039317982643243898093441) (22820844717192647700730903577620781030221877854081) := rfl
  have hBridge3 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt4 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge8 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge10 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge9.trans hBridge8
  have hInt11 : (22820844717192647700730903577620781030221877854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109017840202263305080259392148024941426684633083743996024447849250603251521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31874006518700003039317982643243898093441 : Int) * (178532928387734689729 : Int) * (109017840202263305080259392148024941426684633083743996024447849250603251521 : Int) = (5690559723233256324166607679232827532704019450580840784967489 : Int) * 22820844717192647700730903577620781030221877854081 * 4777116778684884494178241 := rfl
  have hBridge15 : (q11EdgeS001G004082P06LogP2 * (q11EdgeS001G004082P06LogY ^ 2)) = N3.frac (5690559723233256324166607679232827532704019450580840784967489) (109017840202263305080259392148024941426684633083743996024447849250603251521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109017840202263305080259392148024941426684633083743996024447849250603251521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109017840202263305080259392148024941426684633083743996024447849250603251521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5690559723233256324166607679232827532704019450580840784967489 : Int) * 109017840202263305080259392148024941426684633083743996024447849250603251521 = (5690559723233256324166607679232827532704019450580840784967489 : Int) * 109017840202263305080259392148024941426684633083743996024447849250603251521 := rfl
  have hBridge19 : (q11EdgeS001G004082P06LogP2 * (q11EdgeS001G004082P06LogY ^ 2)) = q11EdgeS001G004082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 2 q11EdgeS001G004082P06LogP2 q11EdgeS001G004082P06LogP3 q11EdgeS001G004082P06LogP2_exact hBridge19
theorem q11EdgeS001G004082P06LogP4_exact : (q11EdgeS001G004082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P06LogP4 := by
  have hBridge1 : q11EdgeS001G004082P06LogP4 = N3.frac (1015952291554130287200172382345788166142473490025510388104207546569110154767220481) (520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561) := rfl
  have hBridge2 : q11EdgeS001G004082P06LogP3 = N3.frac (5690559723233256324166607679232827532704019450580840784967489) (109017840202263305080259392148024941426684633083743996024447849250603251521) := rfl
  have hBridge3 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt4 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge8 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge10 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge9.trans hBridge8
  have hInt11 : (109017840202263305080259392148024941426684633083743996024447849250603251521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5690559723233256324166607679232827532704019450580840784967489 : Int) * (178532928387734689729 : Int) * (520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561 : Int) = (1015952291554130287200172382345788166142473490025510388104207546569110154767220481 : Int) * 109017840202263305080259392148024941426684633083743996024447849250603251521 * 4777116778684884494178241 := rfl
  have hBridge15 : (q11EdgeS001G004082P06LogP3 * (q11EdgeS001G004082P06LogY ^ 2)) = N3.frac (1015952291554130287200172382345788166142473490025510388104207546569110154767220481) (520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015952291554130287200172382345788166142473490025510388104207546569110154767220481 : Int) * 520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561 = (1015952291554130287200172382345788166142473490025510388104207546569110154767220481 : Int) * 520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561 := rfl
  have hBridge19 : (q11EdgeS001G004082P06LogP3 * (q11EdgeS001G004082P06LogY ^ 2)) = q11EdgeS001G004082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 3 q11EdgeS001G004082P06LogP3 q11EdgeS001G004082P06LogP4 q11EdgeS001G004082P06LogP3_exact hBridge19
theorem q11EdgeS001G004082P06LogP5_exact : (q11EdgeS001G004082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P06LogP5 := by
  have hBridge1 : q11EdgeS001G004082P06LogP5 = N3.frac (181380937713388497212534951640929568553325189125845025746309589035130875873519275208789771420269139649) (2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201) := rfl
  have hBridge2 : q11EdgeS001G004082P06LogP4 = N3.frac (1015952291554130287200172382345788166142473490025510388104207546569110154767220481) (520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561) := rfl
  have hBridge3 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt4 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge8 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge10 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge9.trans hBridge8
  have hInt11 : (520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1015952291554130287200172382345788166142473490025510388104207546569110154767220481 : Int) * (178532928387734689729 : Int) * (2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201 : Int) = (181380937713388497212534951640929568553325189125845025746309589035130875873519275208789771420269139649 : Int) * 520790953606219576615971189032564104192740567043377979077124480869293109921104415548991589528354561 * 4777116778684884494178241 := rfl
  have hBridge15 : (q11EdgeS001G004082P06LogP4 * (q11EdgeS001G004082P06LogY ^ 2)) = N3.frac (181380937713388497212534951640929568553325189125845025746309589035130875873519275208789771420269139649) (2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181380937713388497212534951640929568553325189125845025746309589035130875873519275208789771420269139649 : Int) * 2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201 = (181380937713388497212534951640929568553325189125845025746309589035130875873519275208789771420269139649 : Int) * 2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201 := rfl
  have hBridge19 : (q11EdgeS001G004082P06LogP4 * (q11EdgeS001G004082P06LogY ^ 2)) = q11EdgeS001G004082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 4 q11EdgeS001G004082P06LogP4 q11EdgeS001G004082P06LogP5 q11EdgeS001G004082P06LogP4_exact hBridge19
theorem q11EdgeS001G004082P06LogP6_exact : (q11EdgeS001G004082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P06LogP6 := by
  have hBridge1 : q11EdgeS001G004082P06LogP6 = N3.frac (32382469963684554815929466914733381359665715830956250517673801917601975304217924505190057248492431764803748795478786965121) (11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441) := rfl
  have hBridge2 : q11EdgeS001G004082P06LogP5 = N3.frac (181380937713388497212534951640929568553325189125845025746309589035130875873519275208789771420269139649) (2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201) := rfl
  have hBridge3 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hInt4 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge8 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge10 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge9.trans hBridge8
  have hInt11 : (2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181380937713388497212534951640929568553325189125845025746309589035130875873519275208789771420269139649 : Int) * (178532928387734689729 : Int) * (11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441 : Int) = (32382469963684554815929466914733381359665715830956250517673801917601975304217924505190057248492431764803748795478786965121 : Int) * 2487879202659572793437411900237321414174434445351116457873259588216597861827770396129597454086676089222175080072200579307201 * 4777116778684884494178241 := rfl
  have hBridge15 : (q11EdgeS001G004082P06LogP5 * (q11EdgeS001G004082P06LogY ^ 2)) = N3.frac (32382469963684554815929466914733381359665715830956250517673801917601975304217924505190057248492431764803748795478786965121) (11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32382469963684554815929466914733381359665715830956250517673801917601975304217924505190057248492431764803748795478786965121 : Int) * 11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441 = (32382469963684554815929466914733381359665715830956250517673801917601975304217924505190057248492431764803748795478786965121 : Int) * 11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441 := rfl
  have hBridge19 : (q11EdgeS001G004082P06LogP5 * (q11EdgeS001G004082P06LogY ^ 2)) = q11EdgeS001G004082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06LogY ^ 2) 5 q11EdgeS001G004082P06LogP5 q11EdgeS001G004082P06LogP6 q11EdgeS001G004082P06LogP5_exact hBridge19
def q11EdgeS001G004082P06LogPositive : QI := ⟨((748679912139 : Rat) / 1099511627776), ((748679912141 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082P06LogPositive_exact : logPos q11EdgeS001G004082P06LogArgument q11EdgeS001G004082P06LogK = q11EdgeS001G004082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082P06LogArgument q11EdgeS001G004082P06LogK q11EdgeS001G004082P06LogDown q11EdgeS001G004082P06LogUp q11EdgeS001G004082P06LogY q11EdgeS001G004082P06LogH0 q11EdgeS001G004082P06LogP6 q11EdgeS001G004082P06LogPositive
    q11EdgeS001G004082P06LogDown_exact q11EdgeS001G004082P06LogUp_exact q11EdgeS001G004082P06LogY_exact q11EdgeS001G004082P06LogH0_exact q11EdgeS001G004082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P06LogDown = N3.frac (1086150006303) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082P06LogUp = N3.frac (33942187697) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G004082P06LogY = N3.frac (-13361621473) (2185661634079) := rfl
  have hBridge7 : q11EdgeS001G004082P06LogH0 = N3.frac (1231515547085620567069202364840526831796899625833103915244631052374548870180990774475121996702507588940592008935837032547534644) (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495) := rfl
  have hBridge8 : q11EdgeS001G004082P06LogP6 = N3.frac (32382469963684554815929466914733381359665715830956250517673801917601975304217924505190057248492431764803748795478786965121) (11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086150006303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086150006302 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185661634079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185661634078 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13361621473 : Int) * 1 < (0 : Int) * 2185661634079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13361621472 rfl
  have hBridge16 : q11EdgeS001G004082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082P06LogY) = N3.frac (13361621473) (2185661634079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13361621473) (2185661634079))
  have hInt18 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13361621473 : Int) * (1231515547085620567069202364840526831796899625833103915244631052374548870180990774475121996702507588940592008935837032547534644 : Int) * (2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 : Int) = (-16455044578272570338482290995035563536370113215357266788173034317370359822498215728641690375434860593334071507929287973315738792481810612 : Int) * 2185661634079 * 1231500205316488532751518890617474100016345050448802646647263496167215941604746346084150739772904664164976664635739286757064495 := rfl
  have hBridge22 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0) = N3.frac (-16455044578272570338482290995035563536370113215357266788173034317370359822498215728641690375434860593334071507929287973315738792481810612) (2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16455044578272570338482290995035563536370113215357266788173034317370359822498215728641690375434860593334071507929287973315738792481810612 : Int) * (2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 : Int) = (-32910089156545140676964581990071127072740226430714533576346068634740719644996431457283380750869721186668143015858575946631477584963621224 : Int) * 1 * 2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) = N3.frac (-32910089156545140676964581990071127072740226430714533576346068634740719644996431457283380750869721186668143015858575946631477584963621224) (2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25976346966876866966270050533768478011253379126954570938513103902165943081365222402889647744718627873930189568305180486924524235279749908752805512786486738855839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13361621473 : Int) * (32382469963684554815929466914733381359665715830956250517673801917601975304217924505190057248492431764803748795478786965121 : Int) * (25976346966876866966270050533768478011253379126954570938513103902165943081365222402889647744718627873930189568305180486924524235279749908752805512786486738855839 : Int) = (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233 : Int) * 2185661634079 * 11884889482366217303132255725371363593670071898720364900962613993978308801590528356945115322694987546017054509989094304903457798990846330897588813441 := rfl
  have hBridge32 : ((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) = N3.frac (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233) (25976346966876866966270050533768478011253379126954570938513103902165943081365222402889647744718627873930189568305180486924524235279749908752805512786486738855839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185661634079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13361621473 : Int) * (-13361621473 : Int) * (4777116778684884494178241 : Int) = (178532928387734689729 : Int) * 2185661634079 * 2185661634079 := rfl
  have hBridge37 : (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) = N3.frac (178532928387734689729) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082P06LogY ^ 2) = (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogY) := pow_two q11EdgeS001G004082P06LogY
  have hBridge39 : (q11EdgeS001G004082P06LogY ^ 2) = N3.frac (178532928387734689729) (4777116778684884494178241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4777116778684884494178241 - (178532928387734689729 : Int) * 1) * (4777116778684884494178241 : Int) = (4776938245756496759488512 : Int) * 1 * 4777116778684884494178241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2)) = N3.frac (4776938245756496759488512) (4777116778684884494178241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25976346966876866966270050533768478011253379126954570938513103902165943081365222402889647744718627873930189568305180486924524235279749908752805512786486738855839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4777116778684884494178241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25975376165134379713670152130229367018255242663691067637545510495017612616767561814398502501228828291716473930931742991410525530691582243312977913707772717826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4776938245756496759488512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233 : Int) * 4777116778684884494178241 * (25975376165134379713670152130229367018255242663691067637545510495017612616767561814398502501228828291716473930931742991410525530691582243312977913707772717826048 : Int) = (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233 : Int) * 25976346966876866966270050533768478011253379126954570938513103902165943081365222402889647744718627873930189568305180486924524235279749908752805512786486738855839 * (4776938245756496759488512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))) = N3.frac (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233) (25975376165134379713670152130229367018255242663691067637545510495017612616767561814398502501228828291716473930931742991410525530691582243312977913707772717826048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25975376165134379713670152130229367018255242663691067637545510495017612616767561814398502501228828291716473930931742991410525530691582243312977913707772717826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12987688082567189856835076065114683509127621331845533818772755247508806308383780907199251250614414145858236965465871495705262765345791121656488956853886358913024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233 : Int) * (12987688082567189856835076065114683509127621331845533818772755247508806308383780907199251250614414145858236965465871495705262765345791121656488956853886358913024 : Int) = (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233 : Int) * 1 * 25975376165134379713670152130229367018255242663691067637545510495017612616767561814398502501228828291716473930931742991410525530691582243312977913707772717826048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2)))) = N3.frac (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233) (12987688082567189856835076065114683509127621331845533818772755247508806308383780907199251250614414145858236965465871495705262765345791121656488956853886358913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G004082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G004082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G004082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((33942187697 : Int) * 1099511627776 - (1086150006303 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G004082P06LogUp - q11EdgeS001G004082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086150006303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086150006303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086150006303 : Int) = (1 : Int) * 1099511627776 * (1086150006303 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082P06LogUp - q11EdgeS001G004082P06LogDown) / q11EdgeS001G004082P06LogDown) = N3.frac (1) (1086150006303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12987688082567189856835076065114683509127621331845533818772755247508806308383780907199251250614414145858236965465871495705262765345791121656488956853886358913024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32910089156545140676964581990071127072740226430714533576346068634740719644996431457283380750869721186668143015858575946631477584963621224 : Int) * 12987688082567189856835076065114683509127621331845533818772755247508806308383780907199251250614414145858236965465871495705262765345791121656488956853886358913024 - (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233 : Int) * 2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105) * (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 : Int) = (-26201577260526108395016953113421568689180201887112983899339246862711144773893336750765402674267457991478595694423565262644720966423549758844641270617847439029893 : Int) * 2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 * 12987688082567189856835076065114683509127621331845533818772755247508806308383780907199251250614414145858236965465871495705262765345791121656488956853886358913024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))))) = N3.frac (-26201577260526108395016953113421568689180201887112983899339246862711144773893336750765402674267457991478595694423565262644720966423549758844641270617847439029893) (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26201577260526108395016953113421568689180201887112983899339246862711144773893336750765402674267457991478595694423565262644720966423549758844641270617847439029893 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960) * (204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 : Int) = (139159299836096106896501533132234192529089755999700874277076780239144651061280782528483950351999006710551402072178285976396360934963109973315902914964517650854107838679956628107 : Int) * 2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))))) + ((q11EdgeS001G004082P06LogK : Rat) * L2.lo)) = N3.frac (139159299836096106896501533132234192529089755999700874277076780239144651061280782528483950351999006710551402072178285976396360934963109973315902914964517650854107838679956628107) (204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12987688082567189856835076065114683509127621331845533818772755247508806308383780907199251250614414145858236965465871495705262765345791121656488956853886358913024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32910089156545140676964581990071127072740226430714533576346068634740719644996431457283380750869721186668143015858575946631477584963621224 : Int) * 12987688082567189856835076065114683509127621331845533818772755247508806308383780907199251250614414145858236965465871495705262765345791121656488956853886358913024 + (432682306015545077826968727581344608445207364748821075040517637711779129892053927540040368877555773146589055536567245229153255643233 : Int) * 2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105) * (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 : Int) = (-26201577260526108395016952970636407704050326204213303797495526075792714406782381987394582229380345127100799606210243533051315828049161431777450344997273076763003 : Int) * 2691642751120660329855949888536225702753184603573033685000037963746523748355888540324589368735003505647103610868653100797663548838892925105 * 12987688082567189856835076065114683509127621331845533818772755247508806308383780907199251250614414145858236965465871495705262765345791121656488956853886358913024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))))) = N3.frac (-26201577260526108395016952970636407704050326204213303797495526075792714406782381987394582229380345127100799606210243533051315828049161431777450344997273076763003) (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086150006303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26201577260526108395016952970636407704050326204213303797495526075792714406782381987394582229380345127100799606210243533051315828049161431777450344997273076763003 : Int) * 1086150006303 + (1 : Int) * 2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960) * (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 : Int) = (-26201577258553113393232854245660471335021558681294981445333921053997466822688557452717099554228935878956394281888168000114035790588688863376495655090627339618683 : Int) * 2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 * 1086150006303 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))))) + ((q11EdgeS001G004082P06LogUp - q11EdgeS001G004082P06LogDown) / q11EdgeS001G004082P06LogDown)) = N3.frac (-26201577258553113393232854245660471335021558681294981445333921053997466822688557452717099554228935878956394281888168000114035790588688863376495655090627339618683) (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26201577258553113393232854245660471335021558681294981445333921053997466822688557452717099554228935878956394281888168000114035790588688863376495655090627339618683 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960) * (204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 : Int) = (139159299836284266362665842386058873208462203085707222432385635613334809049953256809212028828039069229835657850384803729672927848104048702817580806868325828276109742011798216053 : Int) * 2142968533623586326377787550743922779006057519754513080097504615838953040883323849687876456351378334066609099301868796791368356282055535073320677880891249220648960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))))) + ((q11EdgeS001G004082P06LogUp - q11EdgeS001G004082P06LogDown) / q11EdgeS001G004082P06LogDown)) + ((q11EdgeS001G004082P06LogK : Rat) * L2.hi)) = N3.frac (139159299836284266362665842386058873208462203085707222432385635613334809049953256809212028828039069229835657850384803729672927848104048702817580806868325828276109742011798216053) (204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748679912139 : Int) * 204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 ≤ (139159299836096106896501533132234192529089755999700874277076780239144651061280782528483950351999006710551402072178285976396360934963109973315902914964517650854107838679956628107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69093252574121352595487083509700140370516793275837061354570332375666435899556782291873352838553256767488443454548757000384593618803797547639900169492738659240327275007843500032 rfl
  have hInt115 : (139159299836096106896501533132234192529089755999700874277076780239144651061280782528483950351999006710551402072178285976396360934963109973315902914964517650854107838679956628107 : Int) * 1099511627776 < ((748679912139 : Int)+1) * 204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135276152564236413210500041004300063620997176122138200342960854285000319860953075809768917855357183111605594488515817888928947438978903474824916675532443036759672724992156499967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))))) + ((q11EdgeS001G004082P06LogK : Rat) * L2.lo))) = N3.frac (748679912139) 1099511627776 := root129_rdn_cert (748679912139 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748679912141 : Int)-1) * 204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 < (139159299836284266362665842386058873208462203085707222432385635613334809049953256809212028828039069229835657850384803729672927848104048702817580806868325828276109742011798216053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71607368359546449536934566495916778078270555190876228160225333598882045867871275809709637311682278032976366309244626295648199940092308775563384094992680972203669529286963888127 rfl
  have hInt119 : (139159299836284266362665842386058873208462203085707222432385635613334809049953256809212028828039069229835657850384803729672927848104048702817580806868325828276109742011798216053 : Int) * 1099511627776 ≤ (748679912141 : Int) * 204369405138357765805987124514000203991513969397975261697531186660666755760509858101642270693910439879094037943064574889313541057782701022464816845025181696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132762036778811316269052558018083425913243414207099033537305853061784709892638582291932633382228161846117671633819948593665341117690392246901432750032500723796330470713036111872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))))) + ((q11EdgeS001G004082P06LogUp - q11EdgeS001G004082P06LogDown) / q11EdgeS001G004082P06LogDown)) + ((q11EdgeS001G004082P06LogK : Rat) * L2.hi))) = N3.frac (748679912141) 1099511627776 := root129_rup_cert (748679912141 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082P06LogPositive.lo = N3.frac (748679912139) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G004082P06LogPositive.hi = N3.frac (748679912141) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748679912139 : Int) * 1099511627776 = (748679912139 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))))) + ((q11EdgeS001G004082P06LogK : Rat) * L2.lo))) = q11EdgeS001G004082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748679912141 : Int) * 1099511627776 = (748679912141 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082P06LogY * q11EdgeS001G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P06LogY) * q11EdgeS001G004082P06LogP6) / ((1 : Rat) - (q11EdgeS001G004082P06LogY ^ 2))))) + ((q11EdgeS001G004082P06LogUp - q11EdgeS001G004082P06LogDown) / q11EdgeS001G004082P06LogDown)) + ((q11EdgeS001G004082P06LogK : Rat) * L2.hi))) = q11EdgeS001G004082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082P06LogValue : QI := ⟨((748679912139 : Rat) / 1099511627776), ((748679912141 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082P06LogValue_exact : logI q11EdgeS001G004082P06LogArgument = q11EdgeS001G004082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082P06LogArgument q11EdgeS001G004082P06LogK q11EdgeS001G004082P06LogPositive q11EdgeS001G004082P06LogValue q11EdgeS001G004082P06LogK_exact q11EdgeS001G004082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P06LogArgument = N3.frac (193389131702120630956866131625242787540321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (193389131702120630956866131625242787540321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193389131702120630956866131625242787540320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P06LogPositive.lo = N3.frac (748679912139) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082P06LogPositive.hi = N3.frac (748679912141) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G004082P06LogValue.lo = N3.frac (748679912139) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082P06LogValue.hi = N3.frac (748679912141) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748679912139 : Int) * 1099511627776 = (748679912139 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082P06LogPositive.lo = q11EdgeS001G004082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748679912141 : Int) * 1099511627776 = (748679912141 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G004082P06LogPositive.hi = q11EdgeS001G004082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082P06AtanMagnitude : Rat := ((146360318345211801787 : Rat) / 8144845862500000000)
def q11EdgeS001G004082P06AtanReduced : Rat := ((8144845862500000000 : Rat) / 146360318345211801787)
def q11EdgeS001G004082P06AtanRatio : Rat := ((8144845862500000000 : Rat) / 146360318345211801787)
def q11EdgeS001G004082P06AtanDown : Rat := ((15296756719 : Rat) / 274877906944)
def q11EdgeS001G004082P06AtanUp : Rat := ((61187026877 : Rat) / 1099511627776)
def q11EdgeS001G004082P06AtanIndex : Nat := 0
theorem q11EdgeS001G004082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082P06AtanArgument = q11EdgeS001G004082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082P06AtanArgument = N3.frac (146360318345211801787) (8144845862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt5 : (0 : Int) * 8144845862500000000 ≤ (146360318345211801787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146360318345211801787 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082P06AtanMagnitude = N3.frac (146360318345211801787) (8144845862500000000) := rfl
  have hInt8 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (146360318345211801787 : Int) * 8144845862500000000 = (146360318345211801787 : Int) * 8144845862500000000 := rfl
  have hBridge11 : q11EdgeS001G004082P06AtanArgument = q11EdgeS001G004082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082P06AtanMagnitude = q11EdgeS001G004082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G004082P06AtanMagnitude = N3.frac (146360318345211801787) (8144845862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt5 : (1 : Int) * 8144845862500000000 < (146360318345211801787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138215472482711801786 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8144845862500000000 * (146360318345211801787 : Int) = (8144845862500000000 : Int) * 1 * (146360318345211801787 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082P06AtanMagnitude) = N3.frac (8144845862500000000) (146360318345211801787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082P06AtanReduced = N3.frac (8144845862500000000) (146360318345211801787) := rfl
  have hInt14 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8144845862500000000 : Int) * 146360318345211801787 = (8144845862500000000 : Int) * 146360318345211801787 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082P06AtanMagnitude) = q11EdgeS001G004082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082P06AtanIndex_exact : atIdx q11EdgeS001G004082P06AtanReduced = q11EdgeS001G004082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G004082P06AtanReduced = N3.frac (8144845862500000000) (146360318345211801787) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (146360318345211801787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146360318345211801786 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8144845862500000000 : Int) * 8 < (1 : Int) * 146360318345211801787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81201551445211801786 rfl
  have hBridge13 : q11EdgeS001G004082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082P06AtanIndex]
theorem q11EdgeS001G004082P06AtanRatio_exact : (q11EdgeS001G004082P06AtanReduced - (q11EdgeS001G004082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082P06AtanReduced * ((q11EdgeS001G004082P06AtanIndex : Rat) / 4)) = q11EdgeS001G004082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G004082P06AtanReduced = N3.frac (8144845862500000000) (146360318345211801787) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8144845862500000000 : Int) * 1 - (0 : Int) * 146360318345211801787) * (146360318345211801787 : Int) = (8144845862500000000 : Int) * 146360318345211801787 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082P06AtanReduced - ((q11EdgeS001G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (8144845862500000000) (146360318345211801787) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8144845862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 146360318345211801787 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082P06AtanReduced * ((q11EdgeS001G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082P06AtanReduced * ((q11EdgeS001G004082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8144845862500000000 : Int) * 1 * (146360318345211801787 : Int) = (8144845862500000000 : Int) * 146360318345211801787 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P06AtanReduced - ((q11EdgeS001G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P06AtanReduced * ((q11EdgeS001G004082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8144845862500000000) (146360318345211801787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082P06AtanRatio = N3.frac (8144845862500000000) (146360318345211801787) := rfl
  have hInt35 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (146360318345211801787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8144845862500000000 : Int) * 146360318345211801787 = (8144845862500000000 : Int) * 146360318345211801787 := rfl
  have hBridge38 : ((q11EdgeS001G004082P06AtanReduced - ((q11EdgeS001G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P06AtanReduced * ((q11EdgeS001G004082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082P06AtanDown_exact : rdn q11EdgeS001G004082P06AtanRatio = q11EdgeS001G004082P06AtanDown := by
  have hBridge1 : q11EdgeS001G004082P06AtanRatio = N3.frac (8144845862500000000) (146360318345211801787) := rfl
  have hInt2 : 0 < (146360318345211801787 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61187026876 : Int) * 146360318345211801787 ≤ (8144845862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93603314946446172588 rfl
  have hInt4 : (8144845862500000000 : Int) * 1099511627776 < ((61187026876 : Int)+1) * 146360318345211801787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52757003398765629198 rfl
  have hBridge5 : (rdn q11EdgeS001G004082P06AtanRatio) = N3.frac (61187026876) 1099511627776 := root129_rdn_cert (61187026876 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61187026876 : Int) * 274877906944 = (15296756719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082P06AtanRatio) = q11EdgeS001G004082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082P06AtanUp_exact : rup q11EdgeS001G004082P06AtanRatio = q11EdgeS001G004082P06AtanUp := by
  have hBridge1 : q11EdgeS001G004082P06AtanRatio = N3.frac (8144845862500000000) (146360318345211801787) := rfl
  have hInt2 : 0 < (146360318345211801787 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61187026877 : Int)-1) * 146360318345211801787 < (8144845862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93603314946446172587 rfl
  have hInt4 : (8144845862500000000 : Int) * 1099511627776 ≤ (61187026877 : Int) * 146360318345211801787 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52757003398765629199 rfl
  have hBridge5 : (rup q11EdgeS001G004082P06AtanRatio) = N3.frac (61187026877) 1099511627776 := root129_rup_cert (61187026877 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P06AtanUp = N3.frac (61187026877) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61187026877 : Int) * 1099511627776 = (61187026877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082P06AtanRatio) = q11EdgeS001G004082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082P06AtanH0 : Rat := ((8524204850002924885609640169117100693732605658889019190154142862296818789749151557464603205674052282290821803178894053 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G004082P06AtanH1 : Rat := ((37574631894813131270087046720014902841510954769774924658979614724112707798384078163679520289467 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G004082P06AtanH2 : Rat := ((298272231017432167742788740260563489858117762175121855108618641351527333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G004082P06AtanH3 : Rat := ((563832187801001665967616248466011484723205454335 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G004082P06AtanH4 : Rat := ((829030584089975112805847 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G004082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P06AtanP1 : Rat := ((233990766120271644961 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G004082P06AtanP2 : Rat := ((54751678629551664679474128833624836691521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G004082P06AtanP3 : Rat := ((12811387228899698708077504739898798381336403892320219591075681 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G004082P06AtanP4 : Rat := ((2997746312753704454124379923155318628676368180440003157045641286341056909313293441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G004082P06AtanP5 : Rat := ((701444956355458754768835925838105877150065901606176102928325546018081737923185001596790209053562000801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G004082P06AtanP6 : Rat := ((164131642728814301060233947083014186283108213688629985290824109506377358208170501753119320160112477696409580358738669613761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G004082P06AtanH6_exact : hsum (-q11EdgeS001G004082P06AtanDown ^ 2) 6 0 = q11EdgeS001G004082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge8 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (-233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082P06AtanH5_exact : hsum (-q11EdgeS001G004082P06AtanDown ^ 2) 5 1 = q11EdgeS001G004082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge8 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (-233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-233990766120271644961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH6)) = q11EdgeS001G004082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P06AtanDown ^ 2) 5 0 q11EdgeS001G004082P06AtanH6 q11EdgeS001G004082P06AtanH5 q11EdgeS001G004082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6246446b9ce15e71 : q11EdgeS001G004082P06AtanH4 = N3.frac (829030584089975112805847) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanH4_exact : hsum (-q11EdgeS001G004082P06AtanDown ^ 2) 4 2 = q11EdgeS001G004082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge8 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (-233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P06AtanH4 = N3.frac (829030584089975112805847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6246446b9ce15e71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-233990766120271644961 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-233990766120271644961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH5) = N3.frac (-233990766120271644961) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-233990766120271644961 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829030584089975112805847 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH5)) = N3.frac (829030584089975112805847) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829030584089975112805847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829030584089975112805847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH5)) = q11EdgeS001G004082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P06AtanDown ^ 2) 4 1 q11EdgeS001G004082P06AtanH5 q11EdgeS001G004082P06AtanH4 q11EdgeS001G004082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8d01a976c8d89045 : q11EdgeS001G004082P06AtanH3 = N3.frac (563832187801001665967616248466011484723205454335) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanH3_exact : hsum (-q11EdgeS001G004082P06AtanDown ^ 2) 3 3 = q11EdgeS001G004082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge8 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (-233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P06AtanH3 = N3.frac (563832187801001665967616248466011484723205454335) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8d01a976c8d89045
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P06AtanH4 = N3.frac (829030584089975112805847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6246446b9ce15e71
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-233990766120271644961 : Int) * (829030584089975112805847 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-193985501508349561637856490855512754908886967 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH4) = N3.frac (-193985501508349561637856490855512754908886967) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-193985501508349561637856490855512754908886967 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563832187801001665967616248466011484723205454335 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH4)) = N3.frac (563832187801001665967616248466011484723205454335) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563832187801001665967616248466011484723205454335 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563832187801001665967616248466011484723205454335 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH4)) = q11EdgeS001G004082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P06AtanDown ^ 2) 3 2 q11EdgeS001G004082P06AtanH4 q11EdgeS001G004082P06AtanH3 q11EdgeS001G004082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a70e3f1adcc70ea : q11EdgeS001G004082P06AtanH2 = N3.frac (298272231017432167742788740260563489858117762175121855108618641351527333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanH2_exact : hsum (-q11EdgeS001G004082P06AtanDown ^ 2) 2 4 = q11EdgeS001G004082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge8 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (-233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P06AtanH2 = N3.frac (298272231017432167742788740260563489858117762175121855108618641351527333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5a70e3f1adcc70ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P06AtanH3 = N3.frac (563832187801001665967616248466011484723205454335) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8d01a976c8d89045
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-233990766120271644961 : Int) * (563832187801001665967616248466011484723205454335 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-131931525586825260095824604862035010234179036401602512371637818355935 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH3) = N3.frac (-131931525586825260095824604862035010234179036401602512371637818355935) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-131931525586825260095824604862035010234179036401602512371637818355935 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298272231017432167742788740260563489858117762175121855108618641351527333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH3)) = N3.frac (298272231017432167742788740260563489858117762175121855108618641351527333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298272231017432167742788740260563489858117762175121855108618641351527333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298272231017432167742788740260563489858117762175121855108618641351527333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH3)) = q11EdgeS001G004082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P06AtanDown ^ 2) 2 3 q11EdgeS001G004082P06AtanH3 q11EdgeS001G004082P06AtanH2 q11EdgeS001G004082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_449d712abe9335fe : q11EdgeS001G004082P06AtanH1 = N3.frac (37574631894813131270087046720014902841510954769774924658979614724112707798384078163679520289467) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanH1_exact : hsum (-q11EdgeS001G004082P06AtanDown ^ 2) 1 5 = q11EdgeS001G004082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge8 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (-233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P06AtanH1 = N3.frac (37574631894813131270087046720014902841510954769774924658979614724112707798384078163679520289467) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_449d712abe9335fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P06AtanH2 = N3.frac (298272231017432167742788740260563489858117762175121855108618641351527333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5a70e3f1adcc70ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-233990766120271644961 : Int) * (298272231017432167742788740260563489858117762175121855108618641351527333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-69792947848171604153829601790405574720181145171577252776260779956258621242384166589663219013 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH2) = N3.frac (-69792947848171604153829601790405574720181145171577252776260779956258621242384166589663219013) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-69792947848171604153829601790405574720181145171577252776260779956258621242384166589663219013 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37574631894813131270087046720014902841510954769774924658979614724112707798384078163679520289467 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH2)) = N3.frac (37574631894813131270087046720014902841510954769774924658979614724112707798384078163679520289467) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37574631894813131270087046720014902841510954769774924658979614724112707798384078163679520289467 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37574631894813131270087046720014902841510954769774924658979614724112707798384078163679520289467 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH2)) = q11EdgeS001G004082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P06AtanDown ^ 2) 1 4 q11EdgeS001G004082P06AtanH2 q11EdgeS001G004082P06AtanH1 q11EdgeS001G004082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd19d182e802f083 : q11EdgeS001G004082P06AtanH0 = N3.frac (8524204850002924885609640169117100693732605658889019190154142862296818789749151557464603205674052282290821803178894053) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanH0_exact : hsum (-q11EdgeS001G004082P06AtanDown ^ 2) 0 6 = q11EdgeS001G004082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge8 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (-233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P06AtanH0 = N3.frac (8524204850002924885609640169117100693732605658889019190154142862296818789749151557464603205674052282290821803178894053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cd19d182e802f083
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P06AtanH1 = N3.frac (37574631894813131270087046720014902841510954769774924658979614724112707798384078163679520289467) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_449d712abe9335fe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-233990766120271644961 : Int) * (37574631894813131270087046720014902841510954769774924658979614724112707798384078163679520289467 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8792116903754518799539452570250670929975376871154103873409428060145331390713115569798830149462261171363570971925787 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH1) = N3.frac (-8792116903754518799539452570250670929975376871154103873409428060145331390713115569798830149462261171363570971925787) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8792116903754518799539452570250670929975376871154103873409428060145331390713115569798830149462261171363570971925787 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524204850002924885609640169117100693732605658889019190154142862296818789749151557464603205674052282290821803178894053 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH1)) = N3.frac (8524204850002924885609640169117100693732605658889019190154142862296818789749151557464603205674052282290821803178894053) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524204850002924885609640169117100693732605658889019190154142862296818789749151557464603205674052282290821803178894053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524204850002924885609640169117100693732605658889019190154142862296818789749151557464603205674052282290821803178894053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P06AtanDown ^ 2)) * q11EdgeS001G004082P06AtanH1)) = q11EdgeS001G004082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P06AtanDown ^ 2) 0 5 q11EdgeS001G004082P06AtanH1 q11EdgeS001G004082P06AtanH0 q11EdgeS001G004082P06AtanH1_exact hBridge33
theorem q11EdgeS001G004082P06AtanP0_exact : (q11EdgeS001G004082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_029231da4f54e928 : q11EdgeS001G004082P06AtanP1 = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanP1_exact : (q11EdgeS001G004082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G004082P06AtanP1 = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_029231da4f54e928
  have hBridge2 : q11EdgeS001G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge10 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (233990766120271644961 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P06AtanP0 * (q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233990766120271644961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (233990766120271644961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P06AtanP0 * (q11EdgeS001G004082P06AtanDown ^ 2)) = q11EdgeS001G004082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06AtanDown ^ 2) 0 q11EdgeS001G004082P06AtanP0 q11EdgeS001G004082P06AtanP1 q11EdgeS001G004082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2cc7cffa5636f5f2 : q11EdgeS001G004082P06AtanP2 = N3.frac (54751678629551664679474128833624836691521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanP2_exact : (q11EdgeS001G004082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G004082P06AtanP2 = N3.frac (54751678629551664679474128833624836691521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2cc7cffa5636f5f2
  have hBridge2 : q11EdgeS001G004082P06AtanP1 = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_029231da4f54e928
  have hBridge3 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge10 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233990766120271644961 : Int) * (233990766120271644961 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (54751678629551664679474128833624836691521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P06AtanP1 * (q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (54751678629551664679474128833624836691521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54751678629551664679474128833624836691521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (54751678629551664679474128833624836691521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P06AtanP1 * (q11EdgeS001G004082P06AtanDown ^ 2)) = q11EdgeS001G004082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06AtanDown ^ 2) 1 q11EdgeS001G004082P06AtanP1 q11EdgeS001G004082P06AtanP2 q11EdgeS001G004082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_22679524615a164c : q11EdgeS001G004082P06AtanP3 = N3.frac (12811387228899698708077504739898798381336403892320219591075681) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanP3_exact : (q11EdgeS001G004082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G004082P06AtanP3 = N3.frac (12811387228899698708077504739898798381336403892320219591075681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_22679524615a164c
  have hBridge2 : q11EdgeS001G004082P06AtanP2 = N3.frac (54751678629551664679474128833624836691521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2cc7cffa5636f5f2
  have hBridge3 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge10 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54751678629551664679474128833624836691521 : Int) * (233990766120271644961 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (12811387228899698708077504739898798381336403892320219591075681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P06AtanP2 * (q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (12811387228899698708077504739898798381336403892320219591075681) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12811387228899698708077504739898798381336403892320219591075681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (12811387228899698708077504739898798381336403892320219591075681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P06AtanP2 * (q11EdgeS001G004082P06AtanDown ^ 2)) = q11EdgeS001G004082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06AtanDown ^ 2) 2 q11EdgeS001G004082P06AtanP2 q11EdgeS001G004082P06AtanP3 q11EdgeS001G004082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dac17e95daa9d063 : q11EdgeS001G004082P06AtanP4 = N3.frac (2997746312753704454124379923155318628676368180440003157045641286341056909313293441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanP4_exact : (q11EdgeS001G004082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G004082P06AtanP4 = N3.frac (2997746312753704454124379923155318628676368180440003157045641286341056909313293441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dac17e95daa9d063
  have hBridge2 : q11EdgeS001G004082P06AtanP3 = N3.frac (12811387228899698708077504739898798381336403892320219591075681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_22679524615a164c
  have hBridge3 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge10 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12811387228899698708077504739898798381336403892320219591075681 : Int) * (233990766120271644961 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2997746312753704454124379923155318628676368180440003157045641286341056909313293441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P06AtanP3 * (q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (2997746312753704454124379923155318628676368180440003157045641286341056909313293441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2997746312753704454124379923155318628676368180440003157045641286341056909313293441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2997746312753704454124379923155318628676368180440003157045641286341056909313293441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P06AtanP3 * (q11EdgeS001G004082P06AtanDown ^ 2)) = q11EdgeS001G004082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06AtanDown ^ 2) 3 q11EdgeS001G004082P06AtanP3 q11EdgeS001G004082P06AtanP4 q11EdgeS001G004082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9be76280892fba78 : q11EdgeS001G004082P06AtanP5 = N3.frac (701444956355458754768835925838105877150065901606176102928325546018081737923185001596790209053562000801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanP5_exact : (q11EdgeS001G004082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G004082P06AtanP5 = N3.frac (701444956355458754768835925838105877150065901606176102928325546018081737923185001596790209053562000801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9be76280892fba78
  have hBridge2 : q11EdgeS001G004082P06AtanP4 = N3.frac (2997746312753704454124379923155318628676368180440003157045641286341056909313293441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dac17e95daa9d063
  have hBridge3 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge10 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2997746312753704454124379923155318628676368180440003157045641286341056909313293441 : Int) * (233990766120271644961 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (701444956355458754768835925838105877150065901606176102928325546018081737923185001596790209053562000801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P06AtanP4 * (q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (701444956355458754768835925838105877150065901606176102928325546018081737923185001596790209053562000801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (701444956355458754768835925838105877150065901606176102928325546018081737923185001596790209053562000801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (701444956355458754768835925838105877150065901606176102928325546018081737923185001596790209053562000801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P06AtanP4 * (q11EdgeS001G004082P06AtanDown ^ 2)) = q11EdgeS001G004082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06AtanDown ^ 2) 4 q11EdgeS001G004082P06AtanP4 q11EdgeS001G004082P06AtanP5 q11EdgeS001G004082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93a83b7bc1e57f17 : q11EdgeS001G004082P06AtanP6 = N3.frac (164131642728814301060233947083014186283108213688629985290824109506377358208170501753119320160112477696409580358738669613761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanP6_exact : (q11EdgeS001G004082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G004082P06AtanP6 = N3.frac (164131642728814301060233947083014186283108213688629985290824109506377358208170501753119320160112477696409580358738669613761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_93a83b7bc1e57f17
  have hBridge2 : q11EdgeS001G004082P06AtanP5 = N3.frac (701444956355458754768835925838105877150065901606176102928325546018081737923185001596790209053562000801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9be76280892fba78
  have hBridge3 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15296756719 : Int) * (15296756719 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (233990766120271644961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P06AtanDown ^ 2) = (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanDown) := pow_two q11EdgeS001G004082P06AtanDown
  have hBridge10 : (q11EdgeS001G004082P06AtanDown ^ 2) = N3.frac (233990766120271644961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (701444956355458754768835925838105877150065901606176102928325546018081737923185001596790209053562000801 : Int) * (233990766120271644961 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (164131642728814301060233947083014186283108213688629985290824109506377358208170501753119320160112477696409580358738669613761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P06AtanP5 * (q11EdgeS001G004082P06AtanDown ^ 2)) = N3.frac (164131642728814301060233947083014186283108213688629985290824109506377358208170501753119320160112477696409580358738669613761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164131642728814301060233947083014186283108213688629985290824109506377358208170501753119320160112477696409580358738669613761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (164131642728814301060233947083014186283108213688629985290824109506377358208170501753119320160112477696409580358738669613761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P06AtanP5 * (q11EdgeS001G004082P06AtanDown ^ 2)) = q11EdgeS001G004082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P06AtanDown ^ 2) 5 q11EdgeS001G004082P06AtanP5 q11EdgeS001G004082P06AtanP6 q11EdgeS001G004082P06AtanP5_exact hBridge19
def q11EdgeS001G004082P06AtanSeries : QI := ⟨((128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Rat) / (45045 * 2 ^ 494)), ((128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G004082P06AtanShifted : QI := ⟨((128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Rat) / (45045 * 2 ^ 494)), ((128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G004082P06AtanPositive : QI := ⟨((66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813 : Rat) / (859165191650390625 * 2 ^ 494)), ((66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G004082P06AtanValue : QI := ⟨((1665984844383 : Rat) / 1099511627776), ((1665984844385 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5e06751478393f45 : q11EdgeS001G004082P06AtanSeries.lo = N3.frac (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6dfc3bbc007aecb0 : q11EdgeS001G004082P06AtanSeries.hi = N3.frac (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanSeries_exact : atser q11EdgeS001G004082P06AtanRatio = q11EdgeS001G004082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082P06AtanRatio q11EdgeS001G004082P06AtanDown q11EdgeS001G004082P06AtanUp q11EdgeS001G004082P06AtanH0 q11EdgeS001G004082P06AtanP6 q11EdgeS001G004082P06AtanSeries
    q11EdgeS001G004082P06AtanDown_exact q11EdgeS001G004082P06AtanUp_exact q11EdgeS001G004082P06AtanH0_exact q11EdgeS001G004082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P06AtanDown = N3.frac (15296756719) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G004082P06AtanUp = N3.frac (61187026877) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082P06AtanH0 = N3.frac (8524204850002924885609640169117100693732605658889019190154142862296818789749151557464603205674052282290821803178894053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cd19d182e802f083
  have hBridge7 : q11EdgeS001G004082P06AtanP6 = N3.frac (164131642728814301060233947083014186283108213688629985290824109506377358208170501753119320160112477696409580358738669613761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_93a83b7bc1e57f17
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15296756719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15296756719 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15296756719 : Int) * (8524204850002924885609640169117100693732605658889019190154142862296818789749151557464603205674052282290821803178894053 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (130392687813414628413601569668114306334653796801988026372310323474524754594420782411195983691063498173089413129808443164216892107 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanH0) = N3.frac (130392687813414628413601569668114306334653796801988026372310323474524754594420782411195983691063498173089413129808443164216892107) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15296756719 : Int) * (164131642728814301060233947083014186283108213688629985290824109506377358208170501753119320160112477696409580358738669613761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2510681808712497654646422453753987704798453203945638501402284866138869627520301923389629239867912698998290890528506174779419711610159 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanP6) = N3.frac (2510681808712497654646422453753987704798453203945638501402284866138869627520301923389629239867912698998290890528506174779419711610159) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2510681808712497654646422453753987704798453203945638501402284866138869627520301923389629239867912698998290890528506174779419711610159 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2510681808712497654646422453753987704798453203945638501402284866138869627520301923389629239867912698998290890528506174779419711610159 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanP6) / (13 : Rat)) = N3.frac (2510681808712497654646422453753987704798453203945638501402284866138869627520301923389629239867912698998290890528506174779419711610159) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((130392687813414628413601569668114306334653796801988026372310323474524754594420782411195983691063498173089413129808443164216892107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2510681808712497654646422453753987704798453203945638501402284866138869627520301923389629239867912698998290890528506174779419711610159 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanH0) - ((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanP6) / (13 : Rat))) = N3.frac (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((130392687813414628413601569668114306334653796801988026372310323474524754594420782411195983691063498173089413129808443164216892107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2510681808712497654646422453753987704798453203945638501402284866138869627520301923389629239867912698998290890528506174779419711610159 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (128078508176601742213240557509946259010401156124439782824362727990375159352286281047887306759211355410998561481157451143352107561212602053913378794275111 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanH0) + ((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanP6) / (13 : Rat))) = N3.frac (128078508176601742213240557509946259010401156124439782824362727990375159352286281047887306759211355410998561481157451143352107561212602053913378794275111) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61187026877 : Int) * 274877906944 - (15296756719 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G004082P06AtanUp - q11EdgeS001G004082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((128078508176601742213240557509946259010401156124439782824362727990375159352286281047887306759211355410998561481157451143352107561212602053913378794275111 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanH0) + ((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P06AtanUp - q11EdgeS001G004082P06AtanDown)) = N3.frac (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082P06AtanSeries.lo = N3.frac (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e06751478393f45
  have hBridge52 : q11EdgeS001G004082P06AtanSeries.hi = N3.frac (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6dfc3bbc007aecb0
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanH0) - ((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanP6) / (13 : Rat))) = q11EdgeS001G004082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanH0) + ((q11EdgeS001G004082P06AtanDown * q11EdgeS001G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P06AtanUp - q11EdgeS001G004082P06AtanDown)) = q11EdgeS001G004082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11d1f5a45e962f9d : q11EdgeS001G004082P06AtanShifted.lo = N3.frac (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_758fdd86b896e095 : q11EdgeS001G004082P06AtanShifted.hi = N3.frac (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanShifted_exact : atanS q11EdgeS001G004082P06AtanReduced = q11EdgeS001G004082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082P06AtanReduced q11EdgeS001G004082P06AtanRatio q11EdgeS001G004082P06AtanIndex q11EdgeS001G004082P06AtanSeries q11EdgeS001G004082P06AtanShifted
    q11EdgeS001G004082P06AtanIndex_exact q11EdgeS001G004082P06AtanRatio_exact q11EdgeS001G004082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P06AtanSeries.lo = N3.frac (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e06751478393f45
  have hBridge5 : q11EdgeS001G004082P06AtanSeries.hi = N3.frac (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6dfc3bbc007aecb0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082P06AtanSeries.lo) = N3.frac (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082P06AtanSeries.hi) = N3.frac (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082P06AtanShifted.lo = N3.frac (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11d1f5a45e962f9d
  have hBridge17 : q11EdgeS001G004082P06AtanShifted.hi = N3.frac (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_758fdd86b896e095
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082P06AtanSeries.lo) = q11EdgeS001G004082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082P06AtanSeries.hi) = q11EdgeS001G004082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_419eb986c459d35e : q11EdgeS001G004082P06AtanPositive.lo = N3.frac (66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41cb137aea485f1a : q11EdgeS001G004082P06AtanPositive.hi = N3.frac (66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P06AtanPositive_exact : atanP q11EdgeS001G004082P06AtanMagnitude = q11EdgeS001G004082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082P06AtanMagnitude q11EdgeS001G004082P06AtanReduced q11EdgeS001G004082P06AtanShifted q11EdgeS001G004082P06AtanPositive
    q11EdgeS001G004082P06AtanReduced_exact q11EdgeS001G004082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P06AtanMagnitude = N3.frac (146360318345211801787) (8144845862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt7 : (1 : Int) * 8144845862500000000 < (146360318345211801787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138215472482711801786 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082P06AtanShifted.lo = N3.frac (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11d1f5a45e962f9d
  have hBridge24 : q11EdgeS001G004082P06AtanShifted.hi = N3.frac (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_758fdd86b896e095
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (128078508178697131034737876702573093629685326636437208430260983479999461817700162438803659364409965067280256189041262201640380200253630286256479413764391 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P06AtanShifted.hi) = N3.frac (66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (128078508176601724814215623132337512310693551609304988571082024647100344634452158705520788043519026320867929196522447085196236198664810832534777335873241 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P06AtanShifted.lo) = N3.frac (66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082P06AtanPositive.lo = N3.frac (66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_419eb986c459d35e
  have hBridge46 : q11EdgeS001G004082P06AtanPositive.hi = N3.frac (66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41cb137aea485f1a
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P06AtanShifted.hi) = q11EdgeS001G004082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P06AtanShifted.lo) = q11EdgeS001G004082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082P06AtanValue_exact : atanI q11EdgeS001G004082P06AtanArgument = q11EdgeS001G004082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082P06AtanArgument q11EdgeS001G004082P06AtanMagnitude q11EdgeS001G004082P06AtanPositive q11EdgeS001G004082P06AtanValue
    q11EdgeS001G004082P06AtanMagnitude_exact q11EdgeS001G004082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P06AtanArgument = N3.frac (146360318345211801787) (8144845862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt7 : (0 : Int) * 8144845862500000000 ≤ (146360318345211801787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146360318345211801787 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P06AtanPositive.lo = N3.frac (66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_419eb986c459d35e
  have hBridge10 : q11EdgeS001G004082P06AtanPositive.hi = N3.frac (66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41cb137aea485f1a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1665984844383 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34947655919304907494618383888312287916754886758990947761594874773848688731696396978663609381680865571207357783107902172550012024535325787919829380251384978296052645888 rfl
  have hInt13 : (66583366769900427136870164325740726762114306460197950672906971074344577188943089881540127181314419433641681630575624156951101965242948715612477969320186500976934789813 : Int) * 1099511627776 < ((1665984844383 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8995832658502551899939130866698079659009364283616435204170976865627833135533710008311136997223820629072143502005773242551692370612655715711995925348615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G004082P06AtanPositive.lo) = N3.frac (1665984844383) 1099511627776 := root129_rdn_cert (1665984844383 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1665984844385 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34948021044886182575033482016289092575667462662475496894583261005024472210061435849044772169953394245447304048923915590452372243784031305329467419946226466087675887615 rfl
  have hInt17 : (66583366769940393838988881050898966888810295309362334707196523813644587621823982199225479595812826948450447707755922107232821432148040168816406407027187661852027510091 : Int) * 1099511627776 ≤ (1665984844385 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8995467532921276819524032738721275000096788380131886071182590634452049657168671137929974208951291954832197236189759824649332151363950198302357885653773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G004082P06AtanPositive.hi) = N3.frac (1665984844385) 1099511627776 := root129_rup_cert (1665984844385 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082P06AtanValue.lo = N3.frac (1665984844383) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G004082P06AtanValue.hi = N3.frac (1665984844385) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665984844383 : Int) * 1099511627776 = (1665984844383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082P06AtanPositive.lo) = q11EdgeS001G004082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665984844385 : Int) * 1099511627776 = (1665984844385 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082P06AtanPositive.hi) = q11EdgeS001G004082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082P06 : EV := ⟨⟨((-887609995647 : Rat) / 1099511627776), ((-221902498911 : Rat) / 274877906944)⟩, ⟨((748679912139 : Rat) / 2199023255552), ((748679912141 : Rat) / 2199023255552)⟩, ⟨((1665984844383 : Rat) / 1099511627776), ((1665984844385 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G004082P06AtU_exact : edge q11EdgeS001G004082P06U q11EdgeS001G004082Y = q11EdgeS001G004082P06 := by
  refine q11Edge082_exact q11EdgeS001G004082P06U q11EdgeS001G004082Y q11EdgeS001G004082P06LogArgument q11EdgeS001G004082P06AtanArgument q11EdgeS001G004082P06LogValue q11EdgeS001G004082P06AtanValue q11EdgeS001G004082P06
    q11EdgeS001G004082P06LogArgument_exact q11EdgeS001G004082P06AtanArgument_exact q11EdgeS001G004082P06LogValue_exact q11EdgeS001G004082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P06U = N3.frac (439080955035635405361) (312864323564914445000) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (312864323564914445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312864323564914444999 rfl
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (439080955035635405361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439080955035635405361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082P06LogValue.lo = N3.frac (748679912139) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082P06LogValue.hi = N3.frac (748679912141) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748679912139 : Int) * (2199023255552 : Int) = (748679912139 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.lo) = N3.frac (748679912139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748679912141 : Int) * (2199023255552 : Int) = (748679912141 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.hi) = N3.frac (748679912141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082P06AtanValue.lo = N3.frac (1665984844383) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G004082P06AtanValue.hi = N3.frac (1665984844385) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748679912139 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450343343413 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450343343413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (439080955035635405361 : Int) * (-1450343343413 : Int) * (687995923351792473248251248640000 : Int) = (-636818140355356572370150284237093 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.lo) - (1 : Rat))) = N3.frac (-636818140355356572370150284237093) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (1665984844383 : Int) * (2149987260474351478900785152 : Int) = (254422308126760948412578125 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082P06AtanValue.lo) = N3.frac (254422308126760948412578125) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-636818140355356572370150284237093 : Int) * 2149987260474351478900785152 + (254422308126760948412578125 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (-555403001754793068878125284237093 : Int) * 687995923351792473248251248640000 * 2149987260474351478900785152 := rfl
  have hBridge57 : ((q11EdgeS001G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P06AtanValue.lo)) = N3.frac (-555403001754793068878125284237093) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748679912141 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450343343411 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450343343411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (439080955035635405361 : Int) * (-1450343343411 : Int) * (687995923351792473248251248640000 : Int) = (-636818140354478410460079013426371 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636818140354478410460079013426371) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (1665984844385 : Int) * (2149987260474351478900785152 : Int) = (254422308127066380132421875 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082P06AtanValue.hi) = N3.frac (254422308127066380132421875) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636818140354478410460079013426371 : Int) * 2149987260474351478900785152 + (254422308127066380132421875 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (-555403001753817168817704013426371 : Int) * 687995923351792473248251248640000 * 2149987260474351478900785152 := rfl
  have hBridge77 : ((q11EdgeS001G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P06AtanValue.hi)) = N3.frac (-555403001753817168817704013426371) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-887609995647 : Int) * 687995923351792473248251248640000 ≤ (-555403001754793068878125284237093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349151257297637324923915921784832 rfl
  have hInt80 : (-555403001754793068878125284237093 : Int) * 1099511627776 < ((-887609995647 : Int)+1) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338844666054155148324335326855167 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P06AtanValue.lo))) = N3.frac (-887609995647) 1099511627776 := root129_rdn_cert (-887609995647 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-887609995644 : Int)-1) * 687995923351792473248251248640000 < (-555403001753817168817704013426371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46172874574540599818874838319103 rfl
  have hInt84 : (-555403001753817168817704013426371 : Int) * 1099511627776 ≤ (-887609995644 : Int) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641823048777251873429376410320896 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P06AtanValue.hi))) = N3.frac (-887609995644) 1099511627776 := root129_rup_cert (-887609995644 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082P06.g.lo = N3.frac (-887609995647) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-887609995647 : Int) * 1099511627776 = (-887609995647 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P06AtanValue.lo))) = q11EdgeS001G004082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082P06.g.hi = N3.frac (-221902498911) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-887609995644 : Int) * 274877906944 = (-221902498911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P06AtanValue.hi))) = q11EdgeS001G004082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082P06.l.lo = N3.frac (748679912139) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748679912139 : Int) * 2199023255552 = (748679912139 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.lo) = q11EdgeS001G004082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082P06.l.hi = N3.frac (748679912141) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748679912141 : Int) * 2199023255552 = (748679912141 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P06LogValue.hi) = q11EdgeS001G004082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082P06.a.lo = N3.frac (1665984844383) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1665984844383 : Int) * 1099511627776 = (1665984844383 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G004082P06AtanValue.lo = q11EdgeS001G004082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082P06.a.hi = N3.frac (1665984844385) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1665984844385 : Int) * 1099511627776 = (1665984844385 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G004082P06AtanValue.hi = q11EdgeS001G004082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082P06_exact : edge (q11EdgeS001G004082X - pinnedEdge 6) q11EdgeS001G004082Y = q11EdgeS001G004082P06 := by
  rw [q11EdgeS001G004082P06U_exact]
  exact q11EdgeS001G004082P06AtU_exact

end Li2Lean.P0.Q11Data
end
