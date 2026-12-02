/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G016.Coordinates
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
def q11EdgeS002G016082P06U : Rat := ((109380932842711523241 : Rat) / 78554548910875045000)
def q11EdgeS002G016082P06LogArgument : Rat := ((12140172644816754558369755127166483144081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082P06AtanArgument : Rat := ((109380932842711523241 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082P06U_exact : q11EdgeS002G016082X - pinnedEdge 6 = q11EdgeS002G016082P06U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 32 - (32 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (109380932842711523241 : Int) * 78554548910875045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G016082X - pinnedEdge 6) = N3.frac (109380932842711523241) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082P06U = N3.frac (109380932842711523241) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109380932842711523241 : Int) * 78554548910875045000 = (109380932842711523241 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X - pinnedEdge 6) = q11EdgeS002G016082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082P06LogArgument_exact : q11EdgeS002G016082P06U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082P06LogArgument := by
  have hBridge1 : q11EdgeS002G016082P06U = N3.frac (109380932842711523241) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109380932842711523241 : Int) * (109380932842711523241 : Int) * (6170817154591059718602667603752025000000 : Int) = (11964188469541768348643192627166483144081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082P06U * q11EdgeS002G016082P06U) = N3.frac (11964188469541768348643192627166483144081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06U ^ 2) = (q11EdgeS002G016082P06U * q11EdgeS002G016082P06U) := pow_two q11EdgeS002G016082P06U
  have hBridge8 : (q11EdgeS002G016082P06U ^ 2) = N3.frac (11964188469541768348643192627166483144081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt10 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653180546250000 : Int) * (2653180546250000 : Int) * (246832686183642388744106704150081 : Int) = (7039367010999448389062500000000 : Int) * 15710909782175009 * 15710909782175009 := rfl
  have hBridge14 : (q11EdgeS002G016082Y * q11EdgeS002G016082Y) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G016082Y ^ 2) = (q11EdgeS002G016082Y * q11EdgeS002G016082Y) := pow_two q11EdgeS002G016082Y
  have hBridge16 : (q11EdgeS002G016082Y ^ 2) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := hBridge15.trans hBridge14
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11964188469541768348643192627166483144081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (12140172644816754558369755127166483144081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082P06U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (12140172644816754558369755127166483144081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082P06LogArgument = N3.frac (12140172644816754558369755127166483144081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12140172644816754558369755127166483144081 : Int) * 6170817154591059718602667603752025000000 = (12140172644816754558369755127166483144081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082P06U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082P06AtanArgument_exact : q11EdgeS002G016082P06U / q11EdgeS002G016082Y = q11EdgeS002G016082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G016082P06U = N3.frac (109380932842711523241) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109380932842711523241 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (109380932842711523241 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082P06U / q11EdgeS002G016082Y) = N3.frac (109380932842711523241) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082P06AtanArgument = N3.frac (109380932842711523241) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109380932842711523241 : Int) * 13265902731250000000 = (109380932842711523241 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082P06U / q11EdgeS002G016082Y) = q11EdgeS002G016082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082P06LogK : Int := 1
def q11EdgeS002G016082P06LogDown : Rat := ((1081563482743 : Rat) / 1099511627776)
def q11EdgeS002G016082P06LogUp : Rat := ((135195435343 : Rat) / 137438953472)
def q11EdgeS002G016082P06LogY : Rat := ((-17948145033 : Rat) / 2181075110519)
theorem q11EdgeS002G016082P06LogK_exact : logRed q11EdgeS002G016082P06LogArgument = q11EdgeS002G016082P06LogK := by
  have hBridge1 : q11EdgeS002G016082P06LogArgument = N3.frac (12140172644816754558369755127166483144081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (343296178543958724748268062756775750321 : Int) * 12140172644816754558369755127166483144081 + (-675384600032876545138796072615345569357 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082P06LogArgument.num = (12140172644816754558369755127166483144081 : Int) ∧ q11EdgeS002G016082P06LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (343296178543958724748268062756775750321) (-675384600032876545138796072615345569357) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12140172644816754558369755127166483144081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12140172644816754558369755127166483144081 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12140172644816754558369755127166483144081 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6170817154591059718602667603752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6170817154591059718602667603752025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6170817154591059718602667603752025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12341634309182119437205335207504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12140172644816754558369755127166483144081 : Int) * 1 * (12341634309182119437205335207504050000000 : Int) = (12140172644816754558369755127166483144081 : Int) * 6170817154591059718602667603752025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082P06LogArgument / pow2z (1 : Int)) = N3.frac (12140172644816754558369755127166483144081) (12341634309182119437205335207504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12341634309182119437205335207504050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12341634309182119437205335207504049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12140172644816754558369755127166483144081 : Int) * 3 ≤ (4 : Int) * 12341634309182119437205335207504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12946019302278214073712075448516750567757 rfl
  have hBridge42 : (q11EdgeS002G016082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12341634309182119437205335207504050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12341634309182119437205335207504049999999 rfl
  have hInt45 : (2 : Int) * 12341634309182119437205335207504050000000 ≤ (12140172644816754558369755127166483144081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11737249316086024800698594966491349432243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G016082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G016082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12140172644816754558369755127166483144081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G016082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G016082P06LogDown_exact : rdn (q11EdgeS002G016082P06LogArgument / pow2z q11EdgeS002G016082P06LogK) = q11EdgeS002G016082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P06LogArgument = N3.frac (12140172644816754558369755127166483144081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12341634309182119437205335207504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12140172644816754558369755127166483144081 : Int) * 1 * (12341634309182119437205335207504050000000 : Int) = (12140172644816754558369755127166483144081 : Int) * 6170817154591059718602667603752025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P06LogArgument / pow2z q11EdgeS002G016082P06LogK) = N3.frac (12140172644816754558369755127166483144081) (12341634309182119437205335207504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12341634309182119437205335207504050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081563482743 : Int) * 12341634309182119437205335207504050000000 ≤ (12140172644816754558369755127166483144081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4624931344600026908504854020157499593856 rfl
  have hInt18 : (12140172644816754558369755127166483144081 : Int) * 1099511627776 < ((1081563482743 : Int)+1) * 12341634309182119437205335207504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7716702964582092528700481187346550406143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082P06LogArgument / pow2z q11EdgeS002G016082P06LogK)) = N3.frac (1081563482743) 1099511627776 := root129_rdn_cert (1081563482743 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P06LogDown = N3.frac (1081563482743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081563482743 : Int) * 1099511627776 = (1081563482743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082P06LogArgument / pow2z q11EdgeS002G016082P06LogK)) = q11EdgeS002G016082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P06LogUp_exact : rup (q11EdgeS002G016082P06LogArgument / pow2z q11EdgeS002G016082P06LogK) = q11EdgeS002G016082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P06LogArgument = N3.frac (12140172644816754558369755127166483144081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12341634309182119437205335207504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12140172644816754558369755127166483144081 : Int) * 1 * (12341634309182119437205335207504050000000 : Int) = (12140172644816754558369755127166483144081 : Int) * 6170817154591059718602667603752025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P06LogArgument / pow2z q11EdgeS002G016082P06LogK) = N3.frac (12140172644816754558369755127166483144081) (12341634309182119437205335207504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12341634309182119437205335207504050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081563482744 : Int)-1) * 12341634309182119437205335207504050000000 < (12140172644816754558369755127166483144081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4624931344600026908504854020157499593855 rfl
  have hInt18 : (12140172644816754558369755127166483144081 : Int) * 1099511627776 ≤ (1081563482744 : Int) * 12341634309182119437205335207504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7716702964582092528700481187346550406144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082P06LogArgument / pow2z q11EdgeS002G016082P06LogK)) = N3.frac (1081563482744) 1099511627776 := root129_rup_cert (1081563482744 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P06LogUp = N3.frac (135195435343) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081563482744 : Int) * 137438953472 = (135195435343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082P06LogArgument / pow2z q11EdgeS002G016082P06LogK)) = q11EdgeS002G016082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P06LogY_exact : logCoordinate q11EdgeS002G016082P06LogDown = q11EdgeS002G016082P06LogY := by
  have hBridge1 : q11EdgeS002G016082P06LogDown = N3.frac (1081563482743) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1081563482743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-17948145033 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082P06LogDown - (1 : Rat)) = N3.frac (-17948145033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1081563482743 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2181075110519 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082P06LogDown + (1 : Rat)) = N3.frac (2181075110519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17948145033 : Int) * 1099511627776 * (2181075110519 : Int) = (-17948145033 : Int) * 1099511627776 * (2181075110519 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082P06LogDown - (1 : Rat)) / (q11EdgeS002G016082P06LogDown + (1 : Rat))) = N3.frac (-17948145033) (2181075110519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082P06LogDown = ((q11EdgeS002G016082P06LogDown - (1 : Rat)) / (q11EdgeS002G016082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082P06LogDown = N3.frac (-17948145033) (2181075110519) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt23 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17948145033 : Int) * 2181075110519 = (-17948145033 : Int) * 2181075110519 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082P06LogDown = q11EdgeS002G016082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082P06LogH0 : Rat := ((133991951030575768467209087589726504221490015740723745696181211410871076049774546634149441337254140909805941948856090643961556 : Rat) / 133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055)
def q11EdgeS002G016082P06LogH1 : Rat := ((28167305873514589477544141728343514993583197379257557613211570031506677206533367984134457469173107927 : Rat) / 84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765)
def q11EdgeS002G016082P06LogH2 : Rat := ((1184233720051769502423084635195345206420358008309897574585973004504264685216 : Rat) / 5920882196208182113042465864533333307733108538489371841014133223205743808455)
def q11EdgeS002G016082P06LogH3 : Rat := ((248941926887455652985514452559836713379570281419415 : Rat) / 1742501707652609714681884988016951847832442264740717)
def q11EdgeS002G016082P06LogH4 : Rat := ((52330874238171279132082772 : Rat) / 470951775134821338380486739)
def q11EdgeS002G016082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P06LogP1 : Rat := ((322135910125602571089 : Rat) / 4757088637725468064449361)
def q11EdgeS002G016082P06LogP2 : Rat := ((103771544592450297087965417844167298645921 : Rat) / 22629892307176749541323181662557816205616133308321)
def q11EdgeS002G016082P06LogP3 : Rat := ((33428540962428528388890661898451417022691141375293385842377969 : Rat) / 107652403567421492964408470264242423776965609790715851654802422240104432881)
def q11EdgeS002G016082P06LogP4 : Rat := ((10768533467102900495151104976207268812342609281474135175996380331265575000129938241 : Rat) / 512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041)
def q11EdgeS002G016082P06LogP5 : Rat := ((3468931329143203404971019491336366850049580807262911859282710408876218341304573526800616062152382114449 : Rat) / 2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801)
def q11EdgeS002G016082P06LogP6 : Rat := ((1117467350876762043047006350603436982979935895360508197558717759148510471414314851033019205142875996781242580470772656564961 : Rat) / 11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161)
theorem q11EdgeS002G016082P06LogH6_exact : hsum (q11EdgeS002G016082P06LogY ^ 2) 6 0 = q11EdgeS002G016082P06LogH6 := by
  have hBridge1 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt2 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge6 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge8 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082P06LogH5_exact : hsum (q11EdgeS002G016082P06LogY ^ 2) 5 1 = q11EdgeS002G016082P06LogH5 := by
  have hBridge1 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt2 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge6 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge8 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (322135910125602571089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4757088637725468064449361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH6)) = q11EdgeS002G016082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 5 0 q11EdgeS002G016082P06LogH6 q11EdgeS002G016082P06LogH5 q11EdgeS002G016082P06LogH6_exact hBridge32
theorem q11EdgeS002G016082P06LogH4_exact : hsum (q11EdgeS002G016082P06LogY ^ 2) 4 2 = q11EdgeS002G016082P06LogH4 := by
  have hBridge1 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt2 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge6 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge8 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P06LogH4 = N3.frac (52330874238171279132082772) (470951775134821338380486739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52327975014980148708942971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (322135910125602571089 : Int) * (1 : Int) * (52327975014980148708942971 : Int) = (322135910125602571089 : Int) * 4757088637725468064449361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH5) = N3.frac (322135910125602571089) (52327975014980148708942971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52327975014980148708942971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470951775134821338380486739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52327975014980148708942971 + (322135910125602571089 : Int) * 9) * (470951775134821338380486739 : Int) = (52330874238171279132082772 : Int) * 9 * 52327975014980148708942971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH5)) = N3.frac (52330874238171279132082772) (470951775134821338380486739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470951775134821338380486739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470951775134821338380486739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52330874238171279132082772 : Int) * 470951775134821338380486739 = (52330874238171279132082772 : Int) * 470951775134821338380486739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH5)) = q11EdgeS002G016082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 4 1 q11EdgeS002G016082P06LogH5 q11EdgeS002G016082P06LogH4 q11EdgeS002G016082P06LogH5_exact hBridge32
theorem q11EdgeS002G016082P06LogH3_exact : hsum (q11EdgeS002G016082P06LogY ^ 2) 3 3 = q11EdgeS002G016082P06LogH3 := by
  have hBridge1 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt2 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge6 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge8 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P06LogH3 = N3.frac (248941926887455652985514452559836713379570281419415) (1742501707652609714681884988016951847832442264740717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P06LogH4 = N3.frac (52330874238171279132082772) (470951775134821338380486739) := rfl
  have hInt19 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470951775134821338380486739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (248928815378944244954554998288135978261777466391531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (322135910125602571089 : Int) * (52330874238171279132082772 : Int) * (248928815378944244954554998288135978261777466391531 : Int) = (1873072644486861565636324528676445398973575412 : Int) * 4757088637725468064449361 * 470951775134821338380486739 := rfl
  have hBridge23 : ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH4) = N3.frac (1873072644486861565636324528676445398973575412) (248928815378944244954554998288135978261777466391531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (248928815378944244954554998288135978261777466391531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1742501707652609714681884988016951847832442264740717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 248928815378944244954554998288135978261777466391531 + (1873072644486861565636324528676445398973575412 : Int) * 7) * (1742501707652609714681884988016951847832442264740717 : Int) = (248941926887455652985514452559836713379570281419415 : Int) * 7 * 248928815378944244954554998288135978261777466391531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH4)) = N3.frac (248941926887455652985514452559836713379570281419415) (1742501707652609714681884988016951847832442264740717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1742501707652609714681884988016951847832442264740717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1742501707652609714681884988016951847832442264740717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (248941926887455652985514452559836713379570281419415 : Int) * 1742501707652609714681884988016951847832442264740717 = (248941926887455652985514452559836713379570281419415 : Int) * 1742501707652609714681884988016951847832442264740717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH4)) = q11EdgeS002G016082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 3 2 q11EdgeS002G016082P06LogH4 q11EdgeS002G016082P06LogH3 q11EdgeS002G016082P06LogH4_exact hBridge32
theorem q11EdgeS002G016082P06LogH2_exact : hsum (q11EdgeS002G016082P06LogY ^ 2) 2 4 = q11EdgeS002G016082P06LogH2 := by
  have hBridge1 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt2 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge6 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge8 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P06LogH2 = N3.frac (1184233720051769502423084635195345206420358008309897574585973004504264685216) (5920882196208182113042465864533333307733108538489371841014133223205743808455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P06LogH3 = N3.frac (248941926887455652985514452559836713379570281419415) (1742501707652609714681884988016951847832442264740717) := rfl
  have hInt19 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1742501707652609714681884988016951847832442264740717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1184176439241636422608493172906666661546621707697874368202826644641148761691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (322135910125602571089 : Int) * (248941926887455652985514452559836713379570281419415 : Int) * (1184176439241636422608493172906666661546621707697874368202826644641148761691 : Int) = (11456162026615962918292457735708974747260122404641276629271972623184705 : Int) * 4757088637725468064449361 * 1742501707652609714681884988016951847832442264740717 := rfl
  have hBridge23 : ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH3) = N3.frac (11456162026615962918292457735708974747260122404641276629271972623184705) (1184176439241636422608493172906666661546621707697874368202826644641148761691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1184176439241636422608493172906666661546621707697874368202826644641148761691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5920882196208182113042465864533333307733108538489371841014133223205743808455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1184176439241636422608493172906666661546621707697874368202826644641148761691 + (11456162026615962918292457735708974747260122404641276629271972623184705 : Int) * 5) * (5920882196208182113042465864533333307733108538489371841014133223205743808455 : Int) = (1184233720051769502423084635195345206420358008309897574585973004504264685216 : Int) * 5 * 1184176439241636422608493172906666661546621707697874368202826644641148761691 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH3)) = N3.frac (1184233720051769502423084635195345206420358008309897574585973004504264685216) (5920882196208182113042465864533333307733108538489371841014133223205743808455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5920882196208182113042465864533333307733108538489371841014133223205743808455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5920882196208182113042465864533333307733108538489371841014133223205743808455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1184233720051769502423084635195345206420358008309897574585973004504264685216 : Int) * 5920882196208182113042465864533333307733108538489371841014133223205743808455 = (1184233720051769502423084635195345206420358008309897574585973004504264685216 : Int) * 5920882196208182113042465864533333307733108538489371841014133223205743808455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH3)) = q11EdgeS002G016082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 2 3 q11EdgeS002G016082P06LogH3 q11EdgeS002G016082P06LogH2 q11EdgeS002G016082P06LogH3_exact hBridge32
theorem q11EdgeS002G016082P06LogH1_exact : hsum (q11EdgeS002G016082P06LogY ^ 2) 1 5 = q11EdgeS002G016082P06LogH1 := by
  have hBridge1 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt2 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge6 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge8 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P06LogH1 = N3.frac (28167305873514589477544141728343514993583197379257557613211570031506677206533367984134457469173107927) (84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P06LogH2 = N3.frac (1184233720051769502423084635195345206420358008309897574585973004504264685216) (5920882196208182113042465864533333307733108538489371841014133223205743808455) := rfl
  have hInt19 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5920882196208182113042465864533333307733108538489371841014133223205743808455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28166161420892958563096795425710552968978753938715885598772115172556990230261487779547791924631147255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (322135910125602571089 : Int) * (1184233720051769502423084635195345206420358008309897574585973004504264685216 : Int) * (28166161420892958563096795425710552968978753938715885598772115172556990230261487779547791924631147255 : Int) = (381484207210304815782100877654008201481146847224004813151619649895658757293401528888514847320224 : Int) * 4757088637725468064449361 * 5920882196208182113042465864533333307733108538489371841014133223205743808455 := rfl
  have hBridge23 : ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH2) = N3.frac (381484207210304815782100877654008201481146847224004813151619649895658757293401528888514847320224) (28166161420892958563096795425710552968978753938715885598772115172556990230261487779547791924631147255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28166161420892958563096795425710552968978753938715885598772115172556990230261487779547791924631147255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28166161420892958563096795425710552968978753938715885598772115172556990230261487779547791924631147255 + (381484207210304815782100877654008201481146847224004813151619649895658757293401528888514847320224 : Int) * 3) * (84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765 : Int) = (28167305873514589477544141728343514993583197379257557613211570031506677206533367984134457469173107927 : Int) * 3 * 28166161420892958563096795425710552968978753938715885598772115172556990230261487779547791924631147255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH2)) = N3.frac (28167305873514589477544141728343514993583197379257557613211570031506677206533367984134457469173107927) (84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28167305873514589477544141728343514993583197379257557613211570031506677206533367984134457469173107927 : Int) * 84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765 = (28167305873514589477544141728343514993583197379257557613211570031506677206533367984134457469173107927 : Int) * 84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH2)) = q11EdgeS002G016082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 1 4 q11EdgeS002G016082P06LogH2 q11EdgeS002G016082P06LogH1 q11EdgeS002G016082P06LogH2_exact hBridge32
theorem q11EdgeS002G016082P06LogH0_exact : hsum (q11EdgeS002G016082P06LogY ^ 2) 0 6 = q11EdgeS002G016082P06LogH0 := by
  have hBridge1 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt2 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge6 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge8 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P06LogH0 = N3.frac (133991951030575768467209087589726504221490015740723745696181211410871076049774546634149441337254140909805941948856090643961556) (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P06LogH1 = N3.frac (28167305873514589477544141728343514993583197379257557613211570031506677206533367984134457469173107927) (84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765) := rfl
  have hInt19 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (322135910125602571089 : Int) * (28167305873514589477544141728343514993583197379257557613211570031506677206533367984134457469173107927 : Int) * (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 : Int) = (3024566904450284405996276709320266808542108372223473124591151002927350507827501278181934102222073629332873628149362307501 : Int) * 4757088637725468064449361 * 84498484262678875689290386277131658906936261816147656796316345517670970690784463338643375773893441765 := rfl
  have hBridge23 : ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH1) = N3.frac (3024566904450284405996276709320266808542108372223473124591151002927350507827501278181934102222073629332873628149362307501) (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 + (3024566904450284405996276709320266808542108372223473124591151002927350507827501278181934102222073629332873628149362307501 : Int) * 1) * (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 : Int) = (133991951030575768467209087589726504221490015740723745696181211410871076049774546634149441337254140909805941948856090643961556 : Int) * 1 * 133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH1)) = N3.frac (133991951030575768467209087589726504221490015740723745696181211410871076049774546634149441337254140909805941948856090643961556) (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133991951030575768467209087589726504221490015740723745696181211410871076049774546634149441337254140909805941948856090643961556 : Int) * 133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 = (133991951030575768467209087589726504221490015740723745696181211410871076049774546634149441337254140909805941948856090643961556 : Int) * 133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P06LogY ^ 2) * q11EdgeS002G016082P06LogH1)) = q11EdgeS002G016082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 0 5 q11EdgeS002G016082P06LogH1 q11EdgeS002G016082P06LogH0 q11EdgeS002G016082P06LogH1_exact hBridge32
theorem q11EdgeS002G016082P06LogP0_exact : (q11EdgeS002G016082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P06LogP0 := by
  have hBridge1 : q11EdgeS002G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082P06LogP1_exact : (q11EdgeS002G016082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P06LogP1 := by
  have hBridge1 : q11EdgeS002G016082P06LogP1 = N3.frac (322135910125602571089) (4757088637725468064449361) := rfl
  have hBridge2 : q11EdgeS002G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt4 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge8 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge10 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (322135910125602571089 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 1 * 4757088637725468064449361 := rfl
  have hBridge15 : (q11EdgeS002G016082P06LogP0 * (q11EdgeS002G016082P06LogY ^ 2)) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (322135910125602571089 : Int) * 4757088637725468064449361 = (322135910125602571089 : Int) * 4757088637725468064449361 := rfl
  have hBridge19 : (q11EdgeS002G016082P06LogP0 * (q11EdgeS002G016082P06LogY ^ 2)) = q11EdgeS002G016082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 0 q11EdgeS002G016082P06LogP0 q11EdgeS002G016082P06LogP1 q11EdgeS002G016082P06LogP0_exact hBridge19
theorem q11EdgeS002G016082P06LogP2_exact : (q11EdgeS002G016082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P06LogP2 := by
  have hBridge1 : q11EdgeS002G016082P06LogP2 = N3.frac (103771544592450297087965417844167298645921) (22629892307176749541323181662557816205616133308321) := rfl
  have hBridge2 : q11EdgeS002G016082P06LogP1 = N3.frac (322135910125602571089) (4757088637725468064449361) := rfl
  have hBridge3 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt4 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge8 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge10 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge9.trans hBridge8
  have hInt11 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22629892307176749541323181662557816205616133308321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (322135910125602571089 : Int) * (322135910125602571089 : Int) * (22629892307176749541323181662557816205616133308321 : Int) = (103771544592450297087965417844167298645921 : Int) * 4757088637725468064449361 * 4757088637725468064449361 := rfl
  have hBridge15 : (q11EdgeS002G016082P06LogP1 * (q11EdgeS002G016082P06LogY ^ 2)) = N3.frac (103771544592450297087965417844167298645921) (22629892307176749541323181662557816205616133308321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22629892307176749541323181662557816205616133308321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22629892307176749541323181662557816205616133308321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103771544592450297087965417844167298645921 : Int) * 22629892307176749541323181662557816205616133308321 = (103771544592450297087965417844167298645921 : Int) * 22629892307176749541323181662557816205616133308321 := rfl
  have hBridge19 : (q11EdgeS002G016082P06LogP1 * (q11EdgeS002G016082P06LogY ^ 2)) = q11EdgeS002G016082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 1 q11EdgeS002G016082P06LogP1 q11EdgeS002G016082P06LogP2 q11EdgeS002G016082P06LogP1_exact hBridge19
theorem q11EdgeS002G016082P06LogP3_exact : (q11EdgeS002G016082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P06LogP3 := by
  have hBridge1 : q11EdgeS002G016082P06LogP3 = N3.frac (33428540962428528388890661898451417022691141375293385842377969) (107652403567421492964408470264242423776965609790715851654802422240104432881) := rfl
  have hBridge2 : q11EdgeS002G016082P06LogP2 = N3.frac (103771544592450297087965417844167298645921) (22629892307176749541323181662557816205616133308321) := rfl
  have hBridge3 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt4 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge8 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge10 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge9.trans hBridge8
  have hInt11 : (22629892307176749541323181662557816205616133308321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107652403567421492964408470264242423776965609790715851654802422240104432881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103771544592450297087965417844167298645921 : Int) * (322135910125602571089 : Int) * (107652403567421492964408470264242423776965609790715851654802422240104432881 : Int) = (33428540962428528388890661898451417022691141375293385842377969 : Int) * 22629892307176749541323181662557816205616133308321 * 4757088637725468064449361 := rfl
  have hBridge15 : (q11EdgeS002G016082P06LogP2 * (q11EdgeS002G016082P06LogY ^ 2)) = N3.frac (33428540962428528388890661898451417022691141375293385842377969) (107652403567421492964408470264242423776965609790715851654802422240104432881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107652403567421492964408470264242423776965609790715851654802422240104432881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107652403567421492964408470264242423776965609790715851654802422240104432881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33428540962428528388890661898451417022691141375293385842377969 : Int) * 107652403567421492964408470264242423776965609790715851654802422240104432881 = (33428540962428528388890661898451417022691141375293385842377969 : Int) * 107652403567421492964408470264242423776965609790715851654802422240104432881 := rfl
  have hBridge19 : (q11EdgeS002G016082P06LogP2 * (q11EdgeS002G016082P06LogY ^ 2)) = q11EdgeS002G016082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 2 q11EdgeS002G016082P06LogP2 q11EdgeS002G016082P06LogP3 q11EdgeS002G016082P06LogP2_exact hBridge19
theorem q11EdgeS002G016082P06LogP4_exact : (q11EdgeS002G016082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P06LogP4 := by
  have hBridge1 : q11EdgeS002G016082P06LogP4 = N3.frac (10768533467102900495151104976207268812342609281474135175996380331265575000129938241) (512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041) := rfl
  have hBridge2 : q11EdgeS002G016082P06LogP3 = N3.frac (33428540962428528388890661898451417022691141375293385842377969) (107652403567421492964408470264242423776965609790715851654802422240104432881) := rfl
  have hBridge3 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt4 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge8 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge10 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge9.trans hBridge8
  have hInt11 : (107652403567421492964408470264242423776965609790715851654802422240104432881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33428540962428528388890661898451417022691141375293385842377969 : Int) * (322135910125602571089 : Int) * (512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041 : Int) = (10768533467102900495151104976207268812342609281474135175996380331265575000129938241 : Int) * 107652403567421492964408470264242423776965609790715851654802422240104432881 * 4757088637725468064449361 := rfl
  have hBridge15 : (q11EdgeS002G016082P06LogP3 * (q11EdgeS002G016082P06LogY ^ 2)) = N3.frac (10768533467102900495151104976207268812342609281474135175996380331265575000129938241) (512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10768533467102900495151104976207268812342609281474135175996380331265575000129938241 : Int) * 512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041 = (10768533467102900495151104976207268812342609281474135175996380331265575000129938241 : Int) * 512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041 := rfl
  have hBridge19 : (q11EdgeS002G016082P06LogP3 * (q11EdgeS002G016082P06LogY ^ 2)) = q11EdgeS002G016082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 3 q11EdgeS002G016082P06LogP3 q11EdgeS002G016082P06LogP4 q11EdgeS002G016082P06LogP3_exact hBridge19
theorem q11EdgeS002G016082P06LogP5_exact : (q11EdgeS002G016082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P06LogP5 := by
  have hBridge1 : q11EdgeS002G016082P06LogP5 = N3.frac (3468931329143203404971019491336366850049580807262911859282710408876218341304573526800616062152382114449) (2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801) := rfl
  have hBridge2 : q11EdgeS002G016082P06LogP4 = N3.frac (10768533467102900495151104976207268812342609281474135175996380331265575000129938241) (512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041) := rfl
  have hBridge3 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt4 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge8 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge10 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge9.trans hBridge8
  have hInt11 : (512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10768533467102900495151104976207268812342609281474135175996380331265575000129938241 : Int) * (322135910125602571089 : Int) * (2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801 : Int) = (3468931329143203404971019491336366850049580807262911859282710408876218341304573526800616062152382114449 : Int) * 512112025834417428419941735012919144890522798885743374523129366773763458732027050537232580447839041 * 4757088637725468064449361 := rfl
  have hBridge15 : (q11EdgeS002G016082P06LogP4 * (q11EdgeS002G016082P06LogY ^ 2)) = N3.frac (3468931329143203404971019491336366850049580807262911859282710408876218341304573526800616062152382114449) (2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3468931329143203404971019491336366850049580807262911859282710408876218341304573526800616062152382114449 : Int) * 2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801 = (3468931329143203404971019491336366850049580807262911859282710408876218341304573526800616062152382114449 : Int) * 2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801 := rfl
  have hBridge19 : (q11EdgeS002G016082P06LogP4 * (q11EdgeS002G016082P06LogY ^ 2)) = q11EdgeS002G016082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 4 q11EdgeS002G016082P06LogP4 q11EdgeS002G016082P06LogP5 q11EdgeS002G016082P06LogP4_exact hBridge19
theorem q11EdgeS002G016082P06LogP6_exact : (q11EdgeS002G016082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P06LogP6 := by
  have hBridge1 : q11EdgeS002G016082P06LogP6 = N3.frac (1117467350876762043047006350603436982979935895360508197558717759148510471414314851033019205142875996781242580470772656564961) (11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161) := rfl
  have hBridge2 : q11EdgeS002G016082P06LogP5 = N3.frac (3468931329143203404971019491336366850049580807262911859282710408876218341304573526800616062152382114449) (2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801) := rfl
  have hBridge3 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hInt4 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge8 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge10 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge9.trans hBridge8
  have hInt11 : (2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3468931329143203404971019491336366850049580807262911859282710408876218341304573526800616062152382114449 : Int) * (322135910125602571089 : Int) * (11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161 : Int) = (1117467350876762043047006350603436982979935895360508197558717759148510471414314851033019205142875996781242580470772656564961 : Int) * 2436162299339478512414601660236676071903299520588209494964665822906693612713940347870386534602762160657756528640508023302801 * 4757088637725468064449361 := rfl
  have hBridge15 : (q11EdgeS002G016082P06LogP5 * (q11EdgeS002G016082P06LogY ^ 2)) = N3.frac (1117467350876762043047006350603436982979935895360508197558717759148510471414314851033019205142875996781242580470772656564961) (11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1117467350876762043047006350603436982979935895360508197558717759148510471414314851033019205142875996781242580470772656564961 : Int) * 11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161 = (1117467350876762043047006350603436982979935895360508197558717759148510471414314851033019205142875996781242580470772656564961 : Int) * 11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161 := rfl
  have hBridge19 : (q11EdgeS002G016082P06LogP5 * (q11EdgeS002G016082P06LogY ^ 2)) = q11EdgeS002G016082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06LogY ^ 2) 5 q11EdgeS002G016082P06LogP5 q11EdgeS002G016082P06LogP6 q11EdgeS002G016082P06LogP5_exact hBridge19
def q11EdgeS002G016082P06LogPositive : QI := ⟨((744027135343 : Rat) / 1099511627776), ((744027135345 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G016082P06LogPositive_exact : logPos q11EdgeS002G016082P06LogArgument q11EdgeS002G016082P06LogK = q11EdgeS002G016082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082P06LogArgument q11EdgeS002G016082P06LogK q11EdgeS002G016082P06LogDown q11EdgeS002G016082P06LogUp q11EdgeS002G016082P06LogY q11EdgeS002G016082P06LogH0 q11EdgeS002G016082P06LogP6 q11EdgeS002G016082P06LogPositive
    q11EdgeS002G016082P06LogDown_exact q11EdgeS002G016082P06LogUp_exact q11EdgeS002G016082P06LogY_exact q11EdgeS002G016082P06LogH0_exact q11EdgeS002G016082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P06LogDown = N3.frac (1081563482743) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P06LogUp = N3.frac (135195435343) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G016082P06LogY = N3.frac (-17948145033) (2181075110519) := rfl
  have hBridge7 : q11EdgeS002G016082P06LogH0 = N3.frac (133991951030575768467209087589726504221490015740723745696181211410871076049774546634149441337254140909805941948856090643961556) (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055) := rfl
  have hBridge8 : q11EdgeS002G016082P06LogP6 = N3.frac (1117467350876762043047006350603436982979935895360508197558717759148510471414314851033019205142875996781242580470772656564961) (11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1081563482743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081563482742 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2181075110519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2181075110518 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17948145033 : Int) * 1 < (0 : Int) * 2181075110519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17948145032 rfl
  have hBridge16 : q11EdgeS002G016082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082P06LogY) = N3.frac (17948145033) (2181075110519) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17948145033) (2181075110519))
  have hInt18 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17948145033 : Int) * (133991951030575768467209087589726504221490015740723745696181211410871076049774546634149441337254140909805941948856090643961556 : Int) * (292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 : Int) = (-2404906970351407709944896808796011698571389557875962712142069936651948625806126289941536163716962787029015617983247783323216372764351348 : Int) * 2181075110519 * 133988926463671318182803091313017183954681473632351522223056620259868148699266719132871259403151918836176609075227941281654055 := rfl
  have hBridge22 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0) = N3.frac (-2404906970351407709944896808796011698571389557875962712142069936651948625806126289941536163716962787029015617983247783323216372764351348) (292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2404906970351407709944896808796011698571389557875962712142069936651948625806126289941536163716962787029015617983247783323216372764351348 : Int) * (292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 : Int) = (-4809813940702815419889793617592023397142779115751925424284139873303897251612252579883072327433925574058031235966495566646432745528702696 : Int) * 1 * 292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) = N3.frac (-4809813940702815419889793617592023397142779115751925424284139873303897251612252579883072327433925574058031235966495566646432745528702696) (292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25276566685380196938182361040722062470266527382029731025765299802076314059208474019052976564649122353081883334002892989186337727155455700045558303750231718033559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17948145033 : Int) * (1117467350876762043047006350603436982979935895360508197558717759148510471414314851033019205142875996781242580470772656564961 : Int) * (25276566685380196938182361040722062470266527382029731025765299802076314059208474019052976564649122353081883334002892989186337727155455700045558303750231718033559 : Int) = (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713 : Int) * 2181075110519 * 11589039993842983784899481272957734907901206100522143439431715562061158766099867427053965771040371974127901665628797178252605886480614253106633960161 := rfl
  have hBridge32 : ((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) = N3.frac (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713) (25276566685380196938182361040722062470266527382029731025765299802076314059208474019052976564649122353081883334002892989186337727155455700045558303750231718033559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2181075110519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17948145033 : Int) * (-17948145033 : Int) * (4757088637725468064449361 : Int) = (322135910125602571089 : Int) * 2181075110519 * 2181075110519 := rfl
  have hBridge37 : (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) = N3.frac (322135910125602571089) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082P06LogY ^ 2) = (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogY) := pow_two q11EdgeS002G016082P06LogY
  have hBridge39 : (q11EdgeS002G016082P06LogY ^ 2) = N3.frac (322135910125602571089) (4757088637725468064449361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4757088637725468064449361 - (322135910125602571089 : Int) * 1) * (4757088637725468064449361 : Int) = (4756766501815342461878272 : Int) * 1 * 4757088637725468064449361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2)) = N3.frac (4756766501815342461878272) (4757088637725468064449361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25276566685380196938182361040722062470266527382029731025765299802076314059208474019052976564649122353081883334002892989186337727155455700045558303750231718033559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4757088637725468064449361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25274855031376218015709453307898455218899586031775218805194890516125234093665331137507330478906411436248875371594167817475571189732225010854491000532335820013568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4756766501815342461878272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713 : Int) * 4757088637725468064449361 * (25274855031376218015709453307898455218899586031775218805194890516125234093665331137507330478906411436248875371594167817475571189732225010854491000532335820013568 : Int) = (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713 : Int) * 25276566685380196938182361040722062470266527382029731025765299802076314059208474019052976564649122353081883334002892989186337727155455700045558303750231718033559 * (4756766501815342461878272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))) = N3.frac (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713) (25274855031376218015709453307898455218899586031775218805194890516125234093665331137507330478906411436248875371594167817475571189732225010854491000532335820013568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25274855031376218015709453307898455218899586031775218805194890516125234093665331137507330478906411436248875371594167817475571189732225010854491000532335820013568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12637427515688109007854726653949227609449793015887609402597445258062617046832665568753665239453205718124437685797083908737785594866112505427245500266167910006784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713 : Int) * (12637427515688109007854726653949227609449793015887609402597445258062617046832665568753665239453205718124437685797083908737785594866112505427245500266167910006784 : Int) = (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713 : Int) * 1 * 25274855031376218015709453307898455218899586031775218805194890516125234093665331137507330478906411436248875371594167817475571189732225010854491000532335820013568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2)))) = N3.frac (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713) (12637427515688109007854726653949227609449793015887609402597445258062617046832665568753665239453205718124437685797083908737785594866112505427245500266167910006784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G016082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G016082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G016082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135195435343 : Int) * 1099511627776 - (1081563482743 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G016082P06LogUp - q11EdgeS002G016082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081563482743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1081563482743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1081563482743 : Int) = (1 : Int) * 1099511627776 * (1081563482743 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082P06LogUp - q11EdgeS002G016082P06LogDown) / q11EdgeS002G016082P06LogDown) = N3.frac (1) (1081563482743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12637427515688109007854726653949227609449793015887609402597445258062617046832665568753665239453205718124437685797083908737785594866112505427245500266167910006784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4809813940702815419889793617592023397142779115751925424284139873303897251612252579883072327433925574058031235966495566646432745528702696 : Int) * 12637427515688109007854726653949227609449793015887609402597445258062617046832665568753665239453205718124437685797083908737785594866112505427245500266167910006784 - (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713 : Int) * 292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545) * (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 : Int) = (-11439580916549799162653544050793623055685373633316714815717857181693477570031131867293385922713198999051035829083228165987310039835189705573679007211558584489871 : Int) * 292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 * 12637427515688109007854726653949227609449793015887609402597445258062617046832665568753665239453205718124437685797083908737785594866112505427245500266167910006784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))))) = N3.frac (-11439580916549799162653544050793623055685373633316714815717857181693477570031131867293385922713198999051035829083228165987310039835189705573679007211558584489871) (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11439580916549799162653544050793623055685373633316714815717857181693477570031131867293385922713198999051035829083228165987310039835189705573679007211558584489871 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120) * (66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 : Int) = (44854952616223714225122058457867472635345923989268076253992602567657970210772119085692151290733196451944827940055960731376583677730139074223047141046533579502509509869667840929 : Int) * 695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))))) + ((q11EdgeS002G016082P06LogK : Rat) * L2.lo)) = N3.frac (44854952616223714225122058457867472635345923989268076253992602567657970210772119085692151290733196451944827940055960731376583677730139074223047141046533579502509509869667840929) (66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12637427515688109007854726653949227609449793015887609402597445258062617046832665568753665239453205718124437685797083908737785594866112505427245500266167910006784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4809813940702815419889793617592023397142779115751925424284139873303897251612252579883072327433925574058031235966495566646432745528702696 : Int) * 12637427515688109007854726653949227609449793015887609402597445258062617046832665568753665239453205718124437685797083908737785594866112505427245500266167910006784 + (20056466083178424858037059217102534038799841978973112950369282874710228526863323578666418565778717876964183008244601057598619613988713 : Int) * 292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545) * (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 : Int) = (-11439580916549799162653541844582353906058639249240200934439112913710859882988707326672269704588061044085442175777185930328343573775058798667562671363401045731441 : Int) * 292239912595074084144047666630753803317303048590122880706511102603286536924621085526985713948528289352560815494155440416000460516249504545 * 12637427515688109007854726653949227609449793015887609402597445258062617046832665568753665239453205718124437685797083908737785594866112505427245500266167910006784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))))) = N3.frac (-11439580916549799162653541844582353906058639249240200934439112913710859882988707326672269704588061044085442175777185930328343573775058798667562671363401045731441) (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081563482743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11439580916549799162653541844582353906058639249240200934439112913710859882988707326672269704588061044085442175777185930328343573775058798667562671363401045731441 : Int) * 1081563482743 + (1 : Int) * 695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120) * (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 : Int) = (-11439580915907156798656490103349285422861609825585579287275886452907903308298395063909597587068484689848954480365948187532317873562733108791988451281748125247601 : Int) * 695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 * 1081563482743 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))))) + ((q11EdgeS002G016082P06LogUp - q11EdgeS002G016082P06LogDown) / q11EdgeS002G016082P06LogDown)) = N3.frac (-11439580915907156798656490103349285422861609825585579287275886452907903308298395063909597587068484689848954480365948187532317873562733108791988451281748125247601) (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11439580915907156798656490103349285422861609825585579287275886452907903308298395063909597587068484689848954480365948187532317873562733108791988451281748125247601 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120) * (66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 : Int) = (44854952616285001376906203094098626469522538156834217673113554157686675119035859271675545176652816099493840404282417019995800237997711115902645831427340182651996862480698346591 : Int) * 695058513362845995432009965967207518519738615873818517142859489193443937575796606281451588169926314496844072718839614980578207717636187798498502514639235050373120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))))) + ((q11EdgeS002G016082P06LogUp - q11EdgeS002G016082P06LogDown) / q11EdgeS002G016082P06LogDown)) + ((q11EdgeS002G016082P06LogK : Rat) * L2.hi)) = N3.frac (44854952616285001376906203094098626469522538156834217673113554157686675119035859271675545176652816099493840404282417019995800237997711115902645831427340182651996862480698346591) (66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744027135343 : Int) * 66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 ≤ (44854952616223714225122058457867472635345923989268076253992602567657970210772119085692151290733196451944827940055960731376583677730139074223047141046533579502509509869667840929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50747497155002467635305749252978521848439420991933443102905008740097686736561360541361452075551089699217438450272214630608240990729835801824701263309608657718425388284226043904 rfl
  have hInt115 : (44854952616223714225122058457867472635345923989268076253992602567657970210772119085692151290733196451944827940055960731376583677730139074223047141046533579502509509869667840929 : Int) * 1099511627776 < ((744027135343 : Int)+1) * 66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15538448104363185920755992191342873884415290147155999831403948282897683897116752087713749738139698045003683597041438836625245920818415140262329387271678254281574611715773956095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))))) + ((q11EdgeS002G016082P06LogK : Rat) * L2.lo))) = N3.frac (744027135343) 1099511627776 := root129_rdn_cert (744027135343 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744027135345 : Int)-1) * 66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 < (44854952616285001376906203094098626469522538156834217673113554157686675119035859271675545176652816099493840404282417019995800237997711115902645831427340182651996862480698346591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51847487915576465649579345826849750168536085733936133947152795967328041911429638724733295633266405237940238986785024777028495733664857970776172149470409074997460441502230511615 rfl
  have hInt119 : (44854952616285001376906203094098626469522538156834217673113554157686675119035859271675545176652816099493840404282417019995800237997711115902645831427340182651996862480698346591 : Int) * 1099511627776 ≤ (744027135345 : Int) * 66285945259365653556061741444321395732854711139089442934308957022995370633678112629075201813690787744221122047313653467233486911548250942087030650581286912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14438457343789187906482395617471645564318625405153308987156161055667328722248473904341906180424382506280883060528628690204991177883392971310858501110877837002539558497769488384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))))) + ((q11EdgeS002G016082P06LogUp - q11EdgeS002G016082P06LogDown) / q11EdgeS002G016082P06LogDown)) + ((q11EdgeS002G016082P06LogK : Rat) * L2.hi))) = N3.frac (744027135345) 1099511627776 := root129_rup_cert (744027135345 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082P06LogPositive.lo = N3.frac (744027135343) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G016082P06LogPositive.hi = N3.frac (744027135345) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744027135343 : Int) * 1099511627776 = (744027135343 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))))) + ((q11EdgeS002G016082P06LogK : Rat) * L2.lo))) = q11EdgeS002G016082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744027135345 : Int) * 1099511627776 = (744027135345 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082P06LogY * q11EdgeS002G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P06LogY) * q11EdgeS002G016082P06LogP6) / ((1 : Rat) - (q11EdgeS002G016082P06LogY ^ 2))))) + ((q11EdgeS002G016082P06LogUp - q11EdgeS002G016082P06LogDown) / q11EdgeS002G016082P06LogDown)) + ((q11EdgeS002G016082P06LogK : Rat) * L2.hi))) = q11EdgeS002G016082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082P06LogValue : QI := ⟨((744027135343 : Rat) / 1099511627776), ((744027135345 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G016082P06LogValue_exact : logI q11EdgeS002G016082P06LogArgument = q11EdgeS002G016082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082P06LogArgument q11EdgeS002G016082P06LogK q11EdgeS002G016082P06LogPositive q11EdgeS002G016082P06LogValue q11EdgeS002G016082P06LogK_exact q11EdgeS002G016082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P06LogArgument = N3.frac (12140172644816754558369755127166483144081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (12140172644816754558369755127166483144081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12140172644816754558369755127166483144080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P06LogPositive.lo = N3.frac (744027135343) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G016082P06LogPositive.hi = N3.frac (744027135345) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G016082P06LogValue.lo = N3.frac (744027135343) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G016082P06LogValue.hi = N3.frac (744027135345) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (744027135343 : Int) * 1099511627776 = (744027135343 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G016082P06LogPositive.lo = q11EdgeS002G016082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (744027135345 : Int) * 1099511627776 = (744027135345 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G016082P06LogPositive.hi = q11EdgeS002G016082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082P06AtanMagnitude : Rat := ((109380932842711523241 : Rat) / 13265902731250000000)
def q11EdgeS002G016082P06AtanReduced : Rat := ((13265902731250000000 : Rat) / 109380932842711523241)
def q11EdgeS002G016082P06AtanRatio : Rat := ((13265902731250000000 : Rat) / 109380932842711523241)
def q11EdgeS002G016082P06AtanDown : Rat := ((133350611727 : Rat) / 1099511627776)
def q11EdgeS002G016082P06AtanUp : Rat := ((8334413233 : Rat) / 68719476736)
def q11EdgeS002G016082P06AtanIndex : Nat := 0
theorem q11EdgeS002G016082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082P06AtanArgument = q11EdgeS002G016082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082P06AtanArgument = N3.frac (109380932842711523241) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (109380932842711523241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109380932842711523241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082P06AtanMagnitude = N3.frac (109380932842711523241) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109380932842711523241 : Int) * 13265902731250000000 = (109380932842711523241 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082P06AtanArgument = q11EdgeS002G016082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082P06AtanMagnitude = q11EdgeS002G016082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G016082P06AtanMagnitude = N3.frac (109380932842711523241) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (109380932842711523241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96115030111461523240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (109380932842711523241 : Int) = (13265902731250000000 : Int) * 1 * (109380932842711523241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082P06AtanMagnitude) = N3.frac (13265902731250000000) (109380932842711523241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082P06AtanReduced = N3.frac (13265902731250000000) (109380932842711523241) := rfl
  have hInt14 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 109380932842711523241 = (13265902731250000000 : Int) * 109380932842711523241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082P06AtanMagnitude) = q11EdgeS002G016082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082P06AtanIndex_exact : atIdx q11EdgeS002G016082P06AtanReduced = q11EdgeS002G016082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G016082P06AtanReduced = N3.frac (13265902731250000000) (109380932842711523241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (109380932842711523241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109380932842711523240 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 109380932842711523241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3253710992711523240 rfl
  have hBridge13 : q11EdgeS002G016082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082P06AtanIndex]
theorem q11EdgeS002G016082P06AtanRatio_exact : (q11EdgeS002G016082P06AtanReduced - (q11EdgeS002G016082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082P06AtanReduced * ((q11EdgeS002G016082P06AtanIndex : Rat) / 4)) = q11EdgeS002G016082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G016082P06AtanReduced = N3.frac (13265902731250000000) (109380932842711523241) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 109380932842711523241) * (109380932842711523241 : Int) = (13265902731250000000 : Int) * 109380932842711523241 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082P06AtanReduced - ((q11EdgeS002G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (109380932842711523241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 109380932842711523241 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082P06AtanReduced * ((q11EdgeS002G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082P06AtanReduced * ((q11EdgeS002G016082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (109380932842711523241 : Int) = (13265902731250000000 : Int) * 109380932842711523241 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P06AtanReduced - ((q11EdgeS002G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P06AtanReduced * ((q11EdgeS002G016082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (109380932842711523241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082P06AtanRatio = N3.frac (13265902731250000000) (109380932842711523241) := rfl
  have hInt35 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (109380932842711523241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 109380932842711523241 = (13265902731250000000 : Int) * 109380932842711523241 := rfl
  have hBridge38 : ((q11EdgeS002G016082P06AtanReduced - ((q11EdgeS002G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P06AtanReduced * ((q11EdgeS002G016082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082P06AtanDown_exact : rdn q11EdgeS002G016082P06AtanRatio = q11EdgeS002G016082P06AtanDown := by
  have hBridge1 : q11EdgeS002G016082P06AtanRatio = N3.frac (13265902731250000000) (109380932842711523241) := rfl
  have hInt2 : 0 < (109380932842711523241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (133350611727 : Int) * 109380932842711523241 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109285065620672352793 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((133350611727 : Int)+1) * 109380932842711523241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95867222039170447 rfl
  have hBridge5 : (rdn q11EdgeS002G016082P06AtanRatio) = N3.frac (133350611727) 1099511627776 := root129_rdn_cert (133350611727 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133350611727 : Int) * 1099511627776 = (133350611727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082P06AtanRatio) = q11EdgeS002G016082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082P06AtanUp_exact : rup q11EdgeS002G016082P06AtanRatio = q11EdgeS002G016082P06AtanUp := by
  have hBridge1 : q11EdgeS002G016082P06AtanRatio = N3.frac (13265902731250000000) (109380932842711523241) := rfl
  have hInt2 : 0 < (109380932842711523241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((133350611728 : Int)-1) * 109380932842711523241 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109285065620672352792 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (133350611728 : Int) * 109380932842711523241 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95867222039170448 rfl
  have hBridge5 : (rup q11EdgeS002G016082P06AtanRatio) = N3.frac (133350611728) 1099511627776 := root129_rup_cert (133350611728 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P06AtanUp = N3.frac (8334413233) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133350611728 : Int) * 68719476736 = (8334413233 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082P06AtanRatio) = q11EdgeS002G016082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082P06AtanH0 : Rat := ((989334298143444702612201174614419823331893285482908805479236327628314574327667023156215125408056751563142877513447043709117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G016082P06AtanH1 : Rat := ((815172668449247134083837064816257023677991640695245925722829731656382480422367210067412117298458601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G016082P06AtanH2 : Rat := ((134633985984611007930342123423018895869407809298946700920131517795426076157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G016082P06AtanH3 : Rat := ((15894807719304033653419166550376489492422070973511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G016082P06AtanH4 : Rat := ((13138142544929234932465175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G016082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P06AtanP1 : Rat := ((17782385647965109922529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G016082P06AtanP2 : Rat := ((316213239332955522278245380245089932381755841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G016082P06AtanP3 : Rat := ((5623025768810904668365332229756904688319926483330408355160503241889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G016082P06AtanP4 : Rat := ((99990812729441009395940641663752158454057302353517119432948997047422810368323146137617281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G016082P06AtanP5 : Rat := ((1778075193208378825342489566001068416421884677599773920053386660485745408384518775589128833958079166638561623649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G016082P06AtanP6 : Rat := ((31618418796711465515877081512784632321780823159343595998980758374813619837598499908632938928761763237799161342049184455846878844288321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G016082P06AtanH6_exact : hsum (-q11EdgeS002G016082P06AtanDown ^ 2) 6 0 = q11EdgeS002G016082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge8 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (-17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082P06AtanH5_exact : hsum (-q11EdgeS002G016082P06AtanDown ^ 2) 5 1 = q11EdgeS002G016082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge8 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (-17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17782385647965109922529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH6)) = q11EdgeS002G016082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P06AtanDown ^ 2) 5 0 q11EdgeS002G016082P06AtanH6 q11EdgeS002G016082P06AtanH5 q11EdgeS002G016082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6bab020b25cce05a : q11EdgeS002G016082P06AtanH4 = N3.frac (13138142544929234932465175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanH4_exact : hsum (-q11EdgeS002G016082P06AtanDown ^ 2) 4 2 = q11EdgeS002G016082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge8 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (-17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P06AtanH4 = N3.frac (13138142544929234932465175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6bab020b25cce05a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17782385647965109922529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17782385647965109922529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH5) = N3.frac (-17782385647965109922529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17782385647965109922529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13138142544929234932465175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH5)) = N3.frac (13138142544929234932465175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13138142544929234932465175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13138142544929234932465175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH5)) = q11EdgeS002G016082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P06AtanDown ^ 2) 4 1 q11EdgeS002G016082P06AtanH5 q11EdgeS002G016082P06AtanH4 q11EdgeS002G016082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20614a2a19b2f257 : q11EdgeS002G016082P06AtanH3 = N3.frac (15894807719304033653419166550376489492422070973511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanH3_exact : hsum (-q11EdgeS002G016082P06AtanDown ^ 2) 3 3 = q11EdgeS002G016082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge8 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (-17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P06AtanH3 = N3.frac (15894807719304033653419166550376489492422070973511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20614a2a19b2f257
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P06AtanH4 = N3.frac (13138142544929234932465175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6bab020b25cce05a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17782385647965109922529 : Int) * (13138142544929234932465175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25958613047985492403052372786089103399026714175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH4) = N3.frac (-25958613047985492403052372786089103399026714175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25958613047985492403052372786089103399026714175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15894807719304033653419166550376489492422070973511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH4)) = N3.frac (15894807719304033653419166550376489492422070973511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15894807719304033653419166550376489492422070973511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15894807719304033653419166550376489492422070973511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH4)) = q11EdgeS002G016082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P06AtanDown ^ 2) 3 2 q11EdgeS002G016082P06AtanH4 q11EdgeS002G016082P06AtanH3 q11EdgeS002G016082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_21126e66c613f9cb : q11EdgeS002G016082P06AtanH2 = N3.frac (134633985984611007930342123423018895869407809298946700920131517795426076157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanH2_exact : hsum (-q11EdgeS002G016082P06AtanDown ^ 2) 2 4 = q11EdgeS002G016082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge8 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (-17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P06AtanH2 = N3.frac (134633985984611007930342123423018895869407809298946700920131517795426076157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21126e66c613f9cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P06AtanH3 = N3.frac (15894807719304033653419166550376489492422070973511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20614a2a19b2f257
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17782385647965109922529 : Int) * (15894807719304033653419166550376489492422070973511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-282647600664917089514356826837165969861690152095191771046431940821129319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH3) = N3.frac (-282647600664917089514356826837165969861690152095191771046431940821129319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-282647600664917089514356826837165969861690152095191771046431940821129319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134633985984611007930342123423018895869407809298946700920131517795426076157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH3)) = N3.frac (134633985984611007930342123423018895869407809298946700920131517795426076157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134633985984611007930342123423018895869407809298946700920131517795426076157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134633985984611007930342123423018895869407809298946700920131517795426076157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH3)) = q11EdgeS002G016082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P06AtanDown ^ 2) 2 3 q11EdgeS002G016082P06AtanH3 q11EdgeS002G016082P06AtanH2 q11EdgeS002G016082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b054be47d6ff9c1 : q11EdgeS002G016082P06AtanH1 = N3.frac (815172668449247134083837064816257023677991640695245925722829731656382480422367210067412117298458601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanH1_exact : hsum (-q11EdgeS002G016082P06AtanDown ^ 2) 1 5 = q11EdgeS002G016082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge8 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (-17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P06AtanH1 = N3.frac (815172668449247134083837064816257023677991640695245925722829731656382480422367210067412117298458601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b054be47d6ff9c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P06AtanH2 = N3.frac (134633985984611007930342123423018895869407809298946700920131517795426076157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21126e66c613f9cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17782385647965109922529 : Int) * (134633985984611007930342123423018895869407809298946700920131517795426076157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2394113460101082546082097353006846814683200137355130235593762451724038001059800563809428724041053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH2) = N3.frac (-2394113460101082546082097353006846814683200137355130235593762451724038001059800563809428724041053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2394113460101082546082097353006846814683200137355130235593762451724038001059800563809428724041053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815172668449247134083837064816257023677991640695245925722829731656382480422367210067412117298458601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH2)) = N3.frac (815172668449247134083837064816257023677991640695245925722829731656382480422367210067412117298458601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815172668449247134083837064816257023677991640695245925722829731656382480422367210067412117298458601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815172668449247134083837064816257023677991640695245925722829731656382480422367210067412117298458601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH2)) = q11EdgeS002G016082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P06AtanDown ^ 2) 1 4 q11EdgeS002G016082P06AtanH2 q11EdgeS002G016082P06AtanH1 q11EdgeS002G016082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c48b96540574a608 : q11EdgeS002G016082P06AtanH0 = N3.frac (989334298143444702612201174614419823331893285482908805479236327628314574327667023156215125408056751563142877513447043709117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanH0_exact : hsum (-q11EdgeS002G016082P06AtanDown ^ 2) 0 6 = q11EdgeS002G016082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge8 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (-17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P06AtanH0 = N3.frac (989334298143444702612201174614419823331893285482908805479236327628314574327667023156215125408056751563142877513447043709117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c48b96540574a608
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P06AtanH1 = N3.frac (815172668449247134083837064816257023677991640695245925722829731656382480422367210067412117298458601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b054be47d6ff9c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17782385647965109922529 : Int) * (815172668449247134083837064816257023677991640695245925722829731656382480422367210067412117298458601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4831904920015104405327706606739748285043444756342246960567524639834760148816836776198335604796313539679843696060741240643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH1) = N3.frac (-4831904920015104405327706606739748285043444756342246960567524639834760148816836776198335604796313539679843696060741240643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4831904920015104405327706606739748285043444756342246960567524639834760148816836776198335604796313539679843696060741240643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989334298143444702612201174614419823331893285482908805479236327628314574327667023156215125408056751563142877513447043709117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH1)) = N3.frac (989334298143444702612201174614419823331893285482908805479236327628314574327667023156215125408056751563142877513447043709117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989334298143444702612201174614419823331893285482908805479236327628314574327667023156215125408056751563142877513447043709117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989334298143444702612201174614419823331893285482908805479236327628314574327667023156215125408056751563142877513447043709117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P06AtanDown ^ 2)) * q11EdgeS002G016082P06AtanH1)) = q11EdgeS002G016082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P06AtanDown ^ 2) 0 5 q11EdgeS002G016082P06AtanH1 q11EdgeS002G016082P06AtanH0 q11EdgeS002G016082P06AtanH1_exact hBridge33
theorem q11EdgeS002G016082P06AtanP0_exact : (q11EdgeS002G016082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_edc0696dc453bc96 : q11EdgeS002G016082P06AtanP1 = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanP1_exact : (q11EdgeS002G016082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G016082P06AtanP1 = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edc0696dc453bc96
  have hBridge2 : q11EdgeS002G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge10 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17782385647965109922529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P06AtanP0 * (q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17782385647965109922529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17782385647965109922529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P06AtanP0 * (q11EdgeS002G016082P06AtanDown ^ 2)) = q11EdgeS002G016082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06AtanDown ^ 2) 0 q11EdgeS002G016082P06AtanP0 q11EdgeS002G016082P06AtanP1 q11EdgeS002G016082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b9e57a26445eae3 : q11EdgeS002G016082P06AtanP2 = N3.frac (316213239332955522278245380245089932381755841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanP2_exact : (q11EdgeS002G016082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G016082P06AtanP2 = N3.frac (316213239332955522278245380245089932381755841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b9e57a26445eae3
  have hBridge2 : q11EdgeS002G016082P06AtanP1 = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edc0696dc453bc96
  have hBridge3 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge10 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17782385647965109922529 : Int) * (17782385647965109922529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (316213239332955522278245380245089932381755841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P06AtanP1 * (q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (316213239332955522278245380245089932381755841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316213239332955522278245380245089932381755841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (316213239332955522278245380245089932381755841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P06AtanP1 * (q11EdgeS002G016082P06AtanDown ^ 2)) = q11EdgeS002G016082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06AtanDown ^ 2) 1 q11EdgeS002G016082P06AtanP1 q11EdgeS002G016082P06AtanP2 q11EdgeS002G016082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ffd06f9fd32ac021 : q11EdgeS002G016082P06AtanP3 = N3.frac (5623025768810904668365332229756904688319926483330408355160503241889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanP3_exact : (q11EdgeS002G016082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G016082P06AtanP3 = N3.frac (5623025768810904668365332229756904688319926483330408355160503241889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffd06f9fd32ac021
  have hBridge2 : q11EdgeS002G016082P06AtanP2 = N3.frac (316213239332955522278245380245089932381755841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b9e57a26445eae3
  have hBridge3 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge10 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (316213239332955522278245380245089932381755841 : Int) * (17782385647965109922529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5623025768810904668365332229756904688319926483330408355160503241889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P06AtanP2 * (q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (5623025768810904668365332229756904688319926483330408355160503241889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5623025768810904668365332229756904688319926483330408355160503241889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5623025768810904668365332229756904688319926483330408355160503241889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P06AtanP2 * (q11EdgeS002G016082P06AtanDown ^ 2)) = q11EdgeS002G016082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06AtanDown ^ 2) 2 q11EdgeS002G016082P06AtanP2 q11EdgeS002G016082P06AtanP3 q11EdgeS002G016082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb9032bb30560def : q11EdgeS002G016082P06AtanP4 = N3.frac (99990812729441009395940641663752158454057302353517119432948997047422810368323146137617281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanP4_exact : (q11EdgeS002G016082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G016082P06AtanP4 = N3.frac (99990812729441009395940641663752158454057302353517119432948997047422810368323146137617281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb9032bb30560def
  have hBridge2 : q11EdgeS002G016082P06AtanP3 = N3.frac (5623025768810904668365332229756904688319926483330408355160503241889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffd06f9fd32ac021
  have hBridge3 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge10 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5623025768810904668365332229756904688319926483330408355160503241889 : Int) * (17782385647965109922529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (99990812729441009395940641663752158454057302353517119432948997047422810368323146137617281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P06AtanP3 * (q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (99990812729441009395940641663752158454057302353517119432948997047422810368323146137617281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99990812729441009395940641663752158454057302353517119432948997047422810368323146137617281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (99990812729441009395940641663752158454057302353517119432948997047422810368323146137617281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P06AtanP3 * (q11EdgeS002G016082P06AtanDown ^ 2)) = q11EdgeS002G016082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06AtanDown ^ 2) 3 q11EdgeS002G016082P06AtanP3 q11EdgeS002G016082P06AtanP4 q11EdgeS002G016082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2fc69a4369499782 : q11EdgeS002G016082P06AtanP5 = N3.frac (1778075193208378825342489566001068416421884677599773920053386660485745408384518775589128833958079166638561623649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanP5_exact : (q11EdgeS002G016082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G016082P06AtanP5 = N3.frac (1778075193208378825342489566001068416421884677599773920053386660485745408384518775589128833958079166638561623649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fc69a4369499782
  have hBridge2 : q11EdgeS002G016082P06AtanP4 = N3.frac (99990812729441009395940641663752158454057302353517119432948997047422810368323146137617281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb9032bb30560def
  have hBridge3 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge10 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99990812729441009395940641663752158454057302353517119432948997047422810368323146137617281 : Int) * (17782385647965109922529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1778075193208378825342489566001068416421884677599773920053386660485745408384518775589128833958079166638561623649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P06AtanP4 * (q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (1778075193208378825342489566001068416421884677599773920053386660485745408384518775589128833958079166638561623649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1778075193208378825342489566001068416421884677599773920053386660485745408384518775589128833958079166638561623649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1778075193208378825342489566001068416421884677599773920053386660485745408384518775589128833958079166638561623649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P06AtanP4 * (q11EdgeS002G016082P06AtanDown ^ 2)) = q11EdgeS002G016082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06AtanDown ^ 2) 4 q11EdgeS002G016082P06AtanP4 q11EdgeS002G016082P06AtanP5 q11EdgeS002G016082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f770310515cb5f7b : q11EdgeS002G016082P06AtanP6 = N3.frac (31618418796711465515877081512784632321780823159343595998980758374813619837598499908632938928761763237799161342049184455846878844288321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanP6_exact : (q11EdgeS002G016082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G016082P06AtanP6 = N3.frac (31618418796711465515877081512784632321780823159343595998980758374813619837598499908632938928761763237799161342049184455846878844288321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f770310515cb5f7b
  have hBridge2 : q11EdgeS002G016082P06AtanP5 = N3.frac (1778075193208378825342489566001068416421884677599773920053386660485745408384518775589128833958079166638561623649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fc69a4369499782
  have hBridge3 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133350611727 : Int) * (133350611727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17782385647965109922529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P06AtanDown ^ 2) = (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanDown) := pow_two q11EdgeS002G016082P06AtanDown
  have hBridge10 : (q11EdgeS002G016082P06AtanDown ^ 2) = N3.frac (17782385647965109922529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1778075193208378825342489566001068416421884677599773920053386660485745408384518775589128833958079166638561623649 : Int) * (17782385647965109922529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31618418796711465515877081512784632321780823159343595998980758374813619837598499908632938928761763237799161342049184455846878844288321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P06AtanP5 * (q11EdgeS002G016082P06AtanDown ^ 2)) = N3.frac (31618418796711465515877081512784632321780823159343595998980758374813619837598499908632938928761763237799161342049184455846878844288321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31618418796711465515877081512784632321780823159343595998980758374813619837598499908632938928761763237799161342049184455846878844288321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31618418796711465515877081512784632321780823159343595998980758374813619837598499908632938928761763237799161342049184455846878844288321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P06AtanP5 * (q11EdgeS002G016082P06AtanDown ^ 2)) = q11EdgeS002G016082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P06AtanDown ^ 2) 5 q11EdgeS002G016082P06AtanP5 q11EdgeS002G016082P06AtanP6 q11EdgeS002G016082P06AtanP5_exact hBridge19
def q11EdgeS002G016082P06AtanSeries : QI := ⟨((2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Rat) / (5005 * 2 ^ 520)), ((2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G016082P06AtanShifted : QI := ⟨((2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Rat) / (5005 * 2 ^ 520)), ((2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G016082P06AtanPositive : QI := ⟨((475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G016082P06AtanValue : QI := ⟨((1594406332919 : Rat) / 1099511627776), ((1594406332921 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9129729b1de37a16 : q11EdgeS002G016082P06AtanSeries.lo = N3.frac (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5d6c9fc783d69fd : q11EdgeS002G016082P06AtanSeries.hi = N3.frac (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanSeries_exact : atser q11EdgeS002G016082P06AtanRatio = q11EdgeS002G016082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082P06AtanRatio q11EdgeS002G016082P06AtanDown q11EdgeS002G016082P06AtanUp q11EdgeS002G016082P06AtanH0 q11EdgeS002G016082P06AtanP6 q11EdgeS002G016082P06AtanSeries
    q11EdgeS002G016082P06AtanDown_exact q11EdgeS002G016082P06AtanUp_exact q11EdgeS002G016082P06AtanH0_exact q11EdgeS002G016082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P06AtanDown = N3.frac (133350611727) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P06AtanUp = N3.frac (8334413233) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G016082P06AtanH0 = N3.frac (989334298143444702612201174614419823331893285482908805479236327628314574327667023156215125408056751563142877513447043709117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c48b96540574a608
  have hBridge7 : q11EdgeS002G016082P06AtanP6 = N3.frac (31618418796711465515877081512784632321780823159343595998980758374813619837598499908632938928761763237799161342049184455846878844288321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f770310515cb5f7b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (133350611727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133350611727 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (133350611727 : Int) * (989334298143444702612201174614419823331893285482908805479236327628314574327667023156215125408056751563142877513447043709117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (131928333859930551488334621488820826796503236968229737814011013686036739572584007278646361255174388315277566183121195947030458997015059 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanH0) = N3.frac (131928333859930551488334621488820826796503236968229737814011013686036739572584007278646361255174388315277566183121195947030458997015059) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (133350611727 : Int) * (31618418796711465515877081512784632321780823159343595998980758374813619837598499908632938928761763237799161342049184455846878844288321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4216335488381949182456874450669273291314249074316077322244033797783774554954982357433756014452213202407658334129829034908640915729502385311740367 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanP6) = N3.frac (4216335488381949182456874450669273291314249074316077322244033797783774554954982357433756014452213202407658334129829034908640915729502385311740367) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4216335488381949182456874450669273291314249074316077322244033797783774554954982357433756014452213202407658334129829034908640915729502385311740367 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4216335488381949182456874450669273291314249074316077322244033797783774554954982357433756014452213202407658334129829034908640915729502385311740367 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanP6) / (13 : Rat)) = N3.frac (4216335488381949182456874450669273291314249074316077322244033797783774554954982357433756014452213202407658334129829034908640915729502385311740367) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((131928333859930551488334621488820826796503236968229737814011013686036739572584007278646361255174388315277566183121195947030458997015059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4216335488381949182456874450669273291314249074316077322244033797783774554954982357433756014452213202407658334129829034908640915729502385311740367 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanH0) - ((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanP6) / (13 : Rat))) = N3.frac (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((131928333859930551488334621488820826796503236968229737814011013686036739572584007278646361255174388315277566183121195947030458997015059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4216335488381949182456874450669273291314249074316077322244033797783774554954982357433756014452213202407658334129829034908640915729502385311740367 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2073390398847739979787032471874434872791701558102220780393510749143226076177413031809685670168787648174811141101069695731732933359014902250827434106640859998287 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanH0) + ((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanP6) / (13 : Rat))) = N3.frac (2073390398847739979787032471874434872791701558102220780393510749143226076177413031809685670168787648174811141101069695731732933359014902250827434106640859998287) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8334413233 : Int) * 1099511627776 - (133350611727 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G016082P06AtanUp - q11EdgeS002G016082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2073390398847739979787032471874434872791701558102220780393510749143226076177413031809685670168787648174811141101069695731732933359014902250827434106640859998287 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanH0) + ((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P06AtanUp - q11EdgeS002G016082P06AtanDown)) = N3.frac (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082P06AtanSeries.lo = N3.frac (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9129729b1de37a16
  have hBridge52 : q11EdgeS002G016082P06AtanSeries.hi = N3.frac (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5d6c9fc783d69fd
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanH0) - ((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanP6) / (13 : Rat))) = q11EdgeS002G016082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanH0) + ((q11EdgeS002G016082P06AtanDown * q11EdgeS002G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P06AtanUp - q11EdgeS002G016082P06AtanDown)) = q11EdgeS002G016082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a79cf8f8ed43a7cb : q11EdgeS002G016082P06AtanShifted.lo = N3.frac (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bea670803d70b846 : q11EdgeS002G016082P06AtanShifted.hi = N3.frac (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanShifted_exact : atanS q11EdgeS002G016082P06AtanReduced = q11EdgeS002G016082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082P06AtanReduced q11EdgeS002G016082P06AtanRatio q11EdgeS002G016082P06AtanIndex q11EdgeS002G016082P06AtanSeries q11EdgeS002G016082P06AtanShifted
    q11EdgeS002G016082P06AtanIndex_exact q11EdgeS002G016082P06AtanRatio_exact q11EdgeS002G016082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P06AtanSeries.lo = N3.frac (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9129729b1de37a16
  have hBridge5 : q11EdgeS002G016082P06AtanSeries.hi = N3.frac (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5d6c9fc783d69fd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082P06AtanSeries.lo) = N3.frac (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082P06AtanSeries.hi) = N3.frac (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082P06AtanShifted.lo = N3.frac (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a79cf8f8ed43a7cb
  have hBridge17 : q11EdgeS002G016082P06AtanShifted.hi = N3.frac (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bea670803d70b846
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082P06AtanSeries.lo) = q11EdgeS002G016082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082P06AtanSeries.hi) = q11EdgeS002G016082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ddcc65e10cccfa6f : q11EdgeS002G016082P06AtanPositive.lo = N3.frac (475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2d12c295024f1a2 : q11EdgeS002G016082P06AtanPositive.hi = N3.frac (475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P06AtanPositive_exact : atanP q11EdgeS002G016082P06AtanMagnitude = q11EdgeS002G016082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082P06AtanMagnitude q11EdgeS002G016082P06AtanReduced q11EdgeS002G016082P06AtanShifted q11EdgeS002G016082P06AtanPositive
    q11EdgeS002G016082P06AtanReduced_exact q11EdgeS002G016082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P06AtanMagnitude = N3.frac (109380932842711523241) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (109380932842711523241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96115030111461523240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082P06AtanShifted.lo = N3.frac (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a79cf8f8ed43a7cb
  have hBridge24 : q11EdgeS002G016082P06AtanShifted.hi = N3.frac (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bea670803d70b846
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2073390398863364331281364012992499766926816355462492514097548929753276156760338017362478597097489780220643918416724629521995573506606619369102271974598842329167 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P06AtanShifted.hi) = N3.frac (475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2073390398844493401460978371003943079464686217667908808606287369605098170153119525402370333753563656043682936935215798814452965002135248745715717269950819915697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P06AtanShifted.lo) = N3.frac (475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082P06AtanPositive.lo = N3.frac (475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddcc65e10cccfa6f
  have hBridge46 : q11EdgeS002G016082P06AtanPositive.hi = N3.frac (475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d12c295024f1a2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P06AtanShifted.hi) = q11EdgeS002G016082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P06AtanShifted.lo) = q11EdgeS002G016082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082P06AtanValue_exact : atanI q11EdgeS002G016082P06AtanArgument = q11EdgeS002G016082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082P06AtanArgument q11EdgeS002G016082P06AtanMagnitude q11EdgeS002G016082P06AtanPositive q11EdgeS002G016082P06AtanValue
    q11EdgeS002G016082P06AtanMagnitude_exact q11EdgeS002G016082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P06AtanArgument = N3.frac (109380932842711523241) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (109380932842711523241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109380932842711523241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P06AtanPositive.lo = N3.frac (475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddcc65e10cccfa6f
  have hBridge10 : q11EdgeS002G016082P06AtanPositive.hi = N3.frac (475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d12c295024f1a2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1594406332919 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46157624941039004064736391152524490949365702994558042754142631977987238691679371841367696842366045559248286882582253679093925724770037557770019210102470648901416527748661248 rfl
  have hInt13 : (475150393873536133886763423077039469870230403950696321268631515591835820176486407480441005554784483957797455531702521424918799796082350079036441379740167947852845577516656173 : Int) * 1099511627776 < ((1594406332919 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 281508774909364797123583897499918184187520165814352742673134833968435754328428551102447639399456960571555470198586509428928721655473090286868166401594066951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G016082P06AtanPositive.lo) = N3.frac (1594406332919) 1099511627776 := root129_rdn_cert (1594406332919 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1594406332921 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114243309038814184887368276423232861651815041861175617373670195618121525456600863080829695575907692503534502364085788292424483207623099161371846198419316927319828135344603135 rfl
  have hInt17 : (475150393873896068310329886980675275792182483180873049290679423790025004280304666071008925713670235596765818511310776445569587695114127935092197826187435039969675116414982611 : Int) * 1099511627776 ≤ (1594406332921 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 213423090811589616300952012229209813485070826947735168053607270328301467563507059862985640665915313627269254717082974815598164172620028683266339413277220672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G016082P06AtanPositive.hi) = N3.frac (1594406332921) 1099511627776 := root129_rup_cert (1594406332921 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082P06AtanValue.lo = N3.frac (1594406332919) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G016082P06AtanValue.hi = N3.frac (1594406332921) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1594406332919 : Int) * 1099511627776 = (1594406332919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082P06AtanPositive.lo) = q11EdgeS002G016082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1594406332921 : Int) * 1099511627776 = (1594406332921 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082P06AtanPositive.hi) = q11EdgeS002G016082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082P06 : EV := ⟨⟨((-743727485409 : Rat) / 1099511627776), ((-371863742703 : Rat) / 549755813888)⟩, ⟨((744027135343 : Rat) / 2199023255552), ((744027135345 : Rat) / 2199023255552)⟩, ⟨((1594406332919 : Rat) / 1099511627776), ((1594406332921 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G016082P06AtU_exact : edge q11EdgeS002G016082P06U q11EdgeS002G016082Y = q11EdgeS002G016082P06 := by
  refine q11Edge082_exact q11EdgeS002G016082P06U q11EdgeS002G016082Y q11EdgeS002G016082P06LogArgument q11EdgeS002G016082P06AtanArgument q11EdgeS002G016082P06LogValue q11EdgeS002G016082P06AtanValue q11EdgeS002G016082P06
    q11EdgeS002G016082P06LogArgument_exact q11EdgeS002G016082P06AtanArgument_exact q11EdgeS002G016082P06LogValue_exact q11EdgeS002G016082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P06U = N3.frac (109380932842711523241) (78554548910875045000) := rfl
  have hBridge5 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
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
  have hInt17 : 0 < (78554548910875045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78554548910875044999 rfl
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (109380932842711523241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109380932842711523241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082P06LogValue.lo = N3.frac (744027135343) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G016082P06LogValue.hi = N3.frac (744027135345) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (744027135343 : Int) * (2199023255552 : Int) = (744027135343 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.lo) = N3.frac (744027135343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (744027135345 : Int) * (2199023255552 : Int) = (744027135345 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.hi) = N3.frac (744027135345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082P06AtanValue.lo = N3.frac (1594406332919) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G016082P06AtanValue.hi = N3.frac (1594406332921) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((744027135343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1454996120209 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1454996120209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109380932842711523241 : Int) * (-1454996120209 : Int) * (172743279884411257352974499840000 : Int) = (-159148832910986451559071533277369 : Int) * 78554548910875045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.lo) - (1 : Rat))) = N3.frac (-159148832910986451559071533277369) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (1594406332919 : Int) * (1079645499277570358456090624 : Int) = (264390491582405736062734375 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082P06AtanValue.lo) = N3.frac (264390491582405736062734375) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-159148832910986451559071533277369 : Int) * 1079645499277570358456090624 + (264390491582405736062734375 : Int) * 172743279884411257352974499840000) * (172743279884411257352974499840000 : Int) = (-116846354257801533789034033277369 : Int) * 172743279884411257352974499840000 * 1079645499277570358456090624 := rfl
  have hBridge57 : ((q11EdgeS002G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P06AtanValue.lo)) = N3.frac (-116846354257801533789034033277369) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((744027135345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1454996120207 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1454996120207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109380932842711523241 : Int) * (-1454996120207 : Int) * (172743279884411257352974499840000 : Int) = (-159148832910767689693386110230887 : Int) * 78554548910875045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159148832910767689693386110230887) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (1594406332921 : Int) * (1079645499277570358456090624 : Int) = (264390491582737383631015625 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082P06AtanValue.hi) = N3.frac (264390491582737383631015625) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159148832910767689693386110230887 : Int) * 1079645499277570358456090624 + (264390491582737383631015625 : Int) * 172743279884411257352974499840000) * (172743279884411257352974499840000 : Int) = (-116846354257529708312423610230887 : Int) * 172743279884411257352974499840000 * 1079645499277570358456090624 := rfl
  have hBridge77 : ((q11EdgeS002G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P06AtanValue.hi)) = N3.frac (-116846354257529708312423610230887) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172743279884411257352974499840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-743727485409 : Int) * 172743279884411257352974499840000 ≤ (-116846354257801533789034033277369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49763846009411385040131541958656 rfl
  have hInt80 : (-116846354257801533789034033277369 : Int) * 1099511627776 < ((-743727485409 : Int)+1) * 172743279884411257352974499840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122979433874999872312842957881343 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P06AtanValue.lo))) = N3.frac (-743727485409) 1099511627776 := root129_rdn_cert (-743727485409 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172743279884411257352974499840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-743727485406 : Int)-1) * 172743279884411257352974499840000 < (-116846354257529708312423610230887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3152558499502129179591272562687 rfl
  have hInt84 : (-116846354257529708312423610230887 : Int) * 1099511627776 ≤ (-743727485406 : Int) * 172743279884411257352974499840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169590721384909128173383227277312 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P06AtanValue.hi))) = N3.frac (-743727485406) 1099511627776 := root129_rup_cert (-743727485406 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082P06.g.lo = N3.frac (-743727485409) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-743727485409 : Int) * 1099511627776 = (-743727485409 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P06AtanValue.lo))) = q11EdgeS002G016082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082P06.g.hi = N3.frac (-371863742703) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-743727485406 : Int) * 549755813888 = (-371863742703 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P06AtanValue.hi))) = q11EdgeS002G016082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082P06.l.lo = N3.frac (744027135343) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (744027135343 : Int) * 2199023255552 = (744027135343 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.lo) = q11EdgeS002G016082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082P06.l.hi = N3.frac (744027135345) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (744027135345 : Int) * 2199023255552 = (744027135345 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P06LogValue.hi) = q11EdgeS002G016082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082P06.a.lo = N3.frac (1594406332919) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1594406332919 : Int) * 1099511627776 = (1594406332919 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G016082P06AtanValue.lo = q11EdgeS002G016082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082P06.a.hi = N3.frac (1594406332921) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1594406332921 : Int) * 1099511627776 = (1594406332921 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G016082P06AtanValue.hi = q11EdgeS002G016082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082P06_exact : edge (q11EdgeS002G016082X - pinnedEdge 6) q11EdgeS002G016082Y = q11EdgeS002G016082P06 := by
  rw [q11EdgeS002G016082P06U_exact]
  exact q11EdgeS002G016082P06AtU_exact

end Li2Lean.P0.Q11Data
end
