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
def q11EdgeS002G016082P04U : Rat := ((129019570070430284491 : Rat) / 78554548910875045000)
def q11EdgeS002G016082P04LogArgument : Rat := ((16822033636433656254699965213483195129081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082P04AtanArgument : Rat := ((129019570070430284491 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082P04U_exact : q11EdgeS002G016082X - pinnedEdge 4 = q11EdgeS002G016082P04U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 32 - (24 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (129019570070430284491 : Int) * 78554548910875045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G016082X - pinnedEdge 4) = N3.frac (129019570070430284491) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082P04U = N3.frac (129019570070430284491) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129019570070430284491 : Int) * 78554548910875045000 = (129019570070430284491 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X - pinnedEdge 4) = q11EdgeS002G016082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082P04LogArgument_exact : q11EdgeS002G016082P04U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082P04LogArgument := by
  have hBridge1 : q11EdgeS002G016082P04U = N3.frac (129019570070430284491) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129019570070430284491 : Int) * (129019570070430284491 : Int) * (6170817154591059718602667603752025000000 : Int) = (16646049461158670044973402713483195129081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082P04U * q11EdgeS002G016082P04U) = N3.frac (16646049461158670044973402713483195129081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04U ^ 2) = (q11EdgeS002G016082P04U * q11EdgeS002G016082P04U) := pow_two q11EdgeS002G016082P04U
  have hBridge8 : (q11EdgeS002G016082P04U ^ 2) = N3.frac (16646049461158670044973402713483195129081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16646049461158670044973402713483195129081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (16822033636433656254699965213483195129081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082P04U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (16822033636433656254699965213483195129081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082P04LogArgument = N3.frac (16822033636433656254699965213483195129081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16822033636433656254699965213483195129081 : Int) * 6170817154591059718602667603752025000000 = (16822033636433656254699965213483195129081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082P04U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082P04AtanArgument_exact : q11EdgeS002G016082P04U / q11EdgeS002G016082Y = q11EdgeS002G016082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G016082P04U = N3.frac (129019570070430284491) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129019570070430284491 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (129019570070430284491 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082P04U / q11EdgeS002G016082Y) = N3.frac (129019570070430284491) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082P04AtanArgument = N3.frac (129019570070430284491) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129019570070430284491 : Int) * 13265902731250000000 = (129019570070430284491 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082P04U / q11EdgeS002G016082Y) = q11EdgeS002G016082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082P04LogK : Int := 2
def q11EdgeS002G016082P04LogDown : Rat := ((93666796485 : Rat) / 137438953472)
def q11EdgeS002G016082P04LogUp : Rat := ((749334371881 : Rat) / 1099511627776)
def q11EdgeS002G016082P04LogY : Rat := ((-43772156987 : Rat) / 231105749957)
theorem q11EdgeS002G016082P04LogK_exact : logRed q11EdgeS002G016082P04LogArgument = q11EdgeS002G016082P04LogK := by
  have hBridge1 : q11EdgeS002G016082P04LogArgument = N3.frac (16822033636433656254699965213483195129081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2396893761810663141901610544089870634679 : Int) * 16822033636433656254699965213483195129081 + (6534082354739455099770389050505670318672 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082P04LogArgument.num = (16822033636433656254699965213483195129081 : Int) ∧ q11EdgeS002G016082P04LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (-2396893761810663141901610544089870634679) (6534082354739455099770389050505670318672) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16822033636433656254699965213483195129081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16822033636433656254699965213483195129081 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16822033636433656254699965213483195129081 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (16822033636433656254699965213483195129081 : Int) * 1 * (12341634309182119437205335207504050000000 : Int) = (16822033636433656254699965213483195129081 : Int) * 6170817154591059718602667603752025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082P04LogArgument / pow2z (1 : Int)) = N3.frac (16822033636433656254699965213483195129081) (12341634309182119437205335207504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (12341634309182119437205335207504050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12341634309182119437205335207504049999999 rfl
  have hInt41 : (4 : Int) * 12341634309182119437205335207504050000000 < (16822033636433656254699965213483195129081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099563672572491015278554810433385387242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G016082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G016082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16822033636433656254699965213483195129081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G016082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G016082P04LogDown_exact : rdn (q11EdgeS002G016082P04LogArgument / pow2z q11EdgeS002G016082P04LogK) = q11EdgeS002G016082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P04LogArgument = N3.frac (16822033636433656254699965213483195129081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24683268618364238874410670415008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16822033636433656254699965213483195129081 : Int) * 1 * (24683268618364238874410670415008100000000 : Int) = (16822033636433656254699965213483195129081 : Int) * 6170817154591059718602667603752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P04LogArgument / pow2z q11EdgeS002G016082P04LogK) = N3.frac (16822033636433656254699965213483195129081) (24683268618364238874410670415008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24683268618364238874410670415008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749334371880 : Int) * 24683268618364238874410670415008100000000 ≤ (16822033636433656254699965213483195129081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10511598025604481767689680585056744953856 rfl
  have hInt18 : (16822033636433656254699965213483195129081 : Int) * 1099511627776 < ((749334371880 : Int)+1) * 24683268618364238874410670415008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14171670592759757106720989829951355046143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082P04LogArgument / pow2z q11EdgeS002G016082P04LogK)) = N3.frac (749334371880) 1099511627776 := root129_rdn_cert (749334371880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P04LogDown = N3.frac (93666796485) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749334371880 : Int) * 137438953472 = (93666796485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082P04LogArgument / pow2z q11EdgeS002G016082P04LogK)) = q11EdgeS002G016082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P04LogUp_exact : rup (q11EdgeS002G016082P04LogArgument / pow2z q11EdgeS002G016082P04LogK) = q11EdgeS002G016082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P04LogArgument = N3.frac (16822033636433656254699965213483195129081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24683268618364238874410670415008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16822033636433656254699965213483195129081 : Int) * 1 * (24683268618364238874410670415008100000000 : Int) = (16822033636433656254699965213483195129081 : Int) * 6170817154591059718602667603752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P04LogArgument / pow2z q11EdgeS002G016082P04LogK) = N3.frac (16822033636433656254699965213483195129081) (24683268618364238874410670415008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24683268618364238874410670415008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749334371881 : Int)-1) * 24683268618364238874410670415008100000000 < (16822033636433656254699965213483195129081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10511598025604481767689680585056744953855 rfl
  have hInt18 : (16822033636433656254699965213483195129081 : Int) * 1099511627776 ≤ (749334371881 : Int) * 24683268618364238874410670415008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14171670592759757106720989829951355046144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082P04LogArgument / pow2z q11EdgeS002G016082P04LogK)) = N3.frac (749334371881) 1099511627776 := root129_rup_cert (749334371881 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P04LogUp = N3.frac (749334371881) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749334371881 : Int) * 1099511627776 = (749334371881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082P04LogArgument / pow2z q11EdgeS002G016082P04LogK)) = q11EdgeS002G016082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P04LogY_exact : logCoordinate q11EdgeS002G016082P04LogDown = q11EdgeS002G016082P04LogY := by
  have hBridge1 : q11EdgeS002G016082P04LogDown = N3.frac (93666796485) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((93666796485 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-43772156987 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082P04LogDown - (1 : Rat)) = N3.frac (-43772156987) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((93666796485 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (231105749957 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082P04LogDown + (1 : Rat)) = N3.frac (231105749957) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-43772156987 : Int) * 137438953472 * (231105749957 : Int) = (-43772156987 : Int) * 137438953472 * (231105749957 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082P04LogDown - (1 : Rat)) / (q11EdgeS002G016082P04LogDown + (1 : Rat))) = N3.frac (-43772156987) (231105749957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082P04LogDown = ((q11EdgeS002G016082P04LogDown - (1 : Rat)) / (q11EdgeS002G016082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082P04LogDown = N3.frac (-43772156987) (231105749957) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt23 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-43772156987 : Int) * 231105749957 = (-43772156987 : Int) * 231105749957 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082P04LogDown = q11EdgeS002G016082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082P04LogH0 : Rat := ((1524356434529977177632846355152910583560894885037601235061944637682082797317666034820711853827319753517888507292134412 : Rat) / 1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785)
def q11EdgeS002G016082P04LogH1 : Rat := ((9606335956873796897329688693623812635852799854283524162338745885993715742020322349358738244483 : Rat) / 28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465)
def q11EdgeS002G016082P04LogH2 : Rat := ((108367091402996259622324388021877990044523266768413881874445866188591712 : Rat) / 527919549351839901667609245842704638089048768185577588281087476695464785)
def q11EdgeS002G016082P04LogH3 : Rat := ((290519731060804316694780084153002995212879127679 : Rat) / 1976861476912839839558900782576848811950896229093)
def q11EdgeS002G016082P04LogH4 : Rat := ((604752559840712616783860 : Rat) / 5287576898655553144683051)
def q11EdgeS002G016082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P04LogP1 : Rat := ((1916001727294572918169 : Rat) / 53409867663187405501849)
def q11EdgeS002G016082P04LogP2 : Rat := ((3671062618995786968965240559844600370312561 : Rat) / 2852613963799191687675181504439897275542418801)
def q11EdgeS002G016082P04LogP3 : Rat := ((7033762319002466466720217095397455511184209618033436128405820809 : Rat) / 152357734300675296296568324918529477081976556474914166892088737863049)
def q11EdgeS002G016082P04LogP4 : Rat := ((13476700752588206559511233208806789583095042972108958209867652554255313172592834378721 : Rat) / 8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601)
def q11EdgeS002G016082P04LogP5 : Rat := ((25821381920191074555836517589782931979189830057692634481449841431496325981798493937378064826165751087881849 : Rat) / 434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249)
def q11EdgeS002G016082P04LogP6 : Rat := ((49473812360218954842355467125670583744568299183754376322139354612681264663759078002675878396914245173087452461194265633017414481 : Rat) / 23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401)
theorem q11EdgeS002G016082P04LogH6_exact : hsum (q11EdgeS002G016082P04LogY ^ 2) 6 0 = q11EdgeS002G016082P04LogH6 := by
  have hBridge1 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt2 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge6 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge8 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082P04LogH5_exact : hsum (q11EdgeS002G016082P04LogY ^ 2) 5 1 = q11EdgeS002G016082P04LogH5 := by
  have hBridge1 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt2 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge6 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge8 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1916001727294572918169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53409867663187405501849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH6)) = q11EdgeS002G016082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 5 0 q11EdgeS002G016082P04LogH6 q11EdgeS002G016082P04LogH5 q11EdgeS002G016082P04LogH6_exact hBridge32
theorem q11EdgeS002G016082P04LogH4_exact : hsum (q11EdgeS002G016082P04LogY ^ 2) 4 2 = q11EdgeS002G016082P04LogH4 := by
  have hBridge1 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt2 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge6 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge8 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P04LogH4 = N3.frac (604752559840712616783860) (5287576898655553144683051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (587508544295061460520339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1916001727294572918169 : Int) * (1 : Int) * (587508544295061460520339 : Int) = (1916001727294572918169 : Int) * 53409867663187405501849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH5) = N3.frac (1916001727294572918169) (587508544295061460520339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (587508544295061460520339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5287576898655553144683051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 587508544295061460520339 + (1916001727294572918169 : Int) * 9) * (5287576898655553144683051 : Int) = (604752559840712616783860 : Int) * 9 * 587508544295061460520339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH5)) = N3.frac (604752559840712616783860) (5287576898655553144683051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5287576898655553144683051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5287576898655553144683051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (604752559840712616783860 : Int) * 5287576898655553144683051 = (604752559840712616783860 : Int) * 5287576898655553144683051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH5)) = q11EdgeS002G016082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 4 1 q11EdgeS002G016082P04LogH5 q11EdgeS002G016082P04LogH4 q11EdgeS002G016082P04LogH5_exact hBridge32
theorem q11EdgeS002G016082P04LogH3_exact : hsum (q11EdgeS002G016082P04LogY ^ 2) 3 3 = q11EdgeS002G016082P04LogH3 := by
  have hBridge1 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt2 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge6 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge8 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P04LogH3 = N3.frac (290519731060804316694780084153002995212879127679) (1976861476912839839558900782576848811950896229093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P04LogH4 = N3.frac (604752559840712616783860) (5287576898655553144683051) := rfl
  have hInt19 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5287576898655553144683051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282408782416119977079842968939549830278699461299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1916001727294572918169 : Int) * (604752559840712616783860 : Int) * (282408782416119977079842968939549830278699461299 : Int) = (1158706949240619944991016459064737847739952340 : Int) * 53409867663187405501849 * 5287576898655553144683051 := rfl
  have hBridge23 : ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH4) = N3.frac (1158706949240619944991016459064737847739952340) (282408782416119977079842968939549830278699461299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282408782416119977079842968939549830278699461299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1976861476912839839558900782576848811950896229093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282408782416119977079842968939549830278699461299 + (1158706949240619944991016459064737847739952340 : Int) * 7) * (1976861476912839839558900782576848811950896229093 : Int) = (290519731060804316694780084153002995212879127679 : Int) * 7 * 282408782416119977079842968939549830278699461299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH4)) = N3.frac (290519731060804316694780084153002995212879127679) (1976861476912839839558900782576848811950896229093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1976861476912839839558900782576848811950896229093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1976861476912839839558900782576848811950896229093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (290519731060804316694780084153002995212879127679 : Int) * 1976861476912839839558900782576848811950896229093 = (290519731060804316694780084153002995212879127679 : Int) * 1976861476912839839558900782576848811950896229093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH4)) = q11EdgeS002G016082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 3 2 q11EdgeS002G016082P04LogH4 q11EdgeS002G016082P04LogH3 q11EdgeS002G016082P04LogH4_exact hBridge32
theorem q11EdgeS002G016082P04LogH2_exact : hsum (q11EdgeS002G016082P04LogY ^ 2) 2 4 = q11EdgeS002G016082P04LogH2 := by
  have hBridge1 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt2 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge6 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge8 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P04LogH2 = N3.frac (108367091402996259622324388021877990044523266768413881874445866188591712) (527919549351839901667609245842704638089048768185577588281087476695464785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P04LogH3 = N3.frac (290519731060804316694780084153002995212879127679) (1976861476912839839558900782576848811950896229093) := rfl
  have hInt19 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1976861476912839839558900782576848811950896229093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105583909870367980333521849168540927617809753637115517656217495339092957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1916001727294572918169 : Int) * (290519731060804316694780084153002995212879127679 : Int) * (105583909870367980333521849168540927617809753637115517656217495339092957 : Int) = (556636306525655857760507770667412485342702626259672843645674169899751 : Int) * 53409867663187405501849 * 1976861476912839839558900782576848811950896229093 := rfl
  have hBridge23 : ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH3) = N3.frac (556636306525655857760507770667412485342702626259672843645674169899751) (105583909870367980333521849168540927617809753637115517656217495339092957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105583909870367980333521849168540927617809753637115517656217495339092957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (527919549351839901667609245842704638089048768185577588281087476695464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105583909870367980333521849168540927617809753637115517656217495339092957 + (556636306525655857760507770667412485342702626259672843645674169899751 : Int) * 5) * (527919549351839901667609245842704638089048768185577588281087476695464785 : Int) = (108367091402996259622324388021877990044523266768413881874445866188591712 : Int) * 5 * 105583909870367980333521849168540927617809753637115517656217495339092957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH3)) = N3.frac (108367091402996259622324388021877990044523266768413881874445866188591712) (527919549351839901667609245842704638089048768185577588281087476695464785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (527919549351839901667609245842704638089048768185577588281087476695464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (527919549351839901667609245842704638089048768185577588281087476695464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108367091402996259622324388021877990044523266768413881874445866188591712 : Int) * 527919549351839901667609245842704638089048768185577588281087476695464785 = (108367091402996259622324388021877990044523266768413881874445866188591712 : Int) * 527919549351839901667609245842704638089048768185577588281087476695464785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH3)) = q11EdgeS002G016082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 2 3 q11EdgeS002G016082P04LogH3 q11EdgeS002G016082P04LogH2 q11EdgeS002G016082P04LogH3_exact hBridge32
theorem q11EdgeS002G016082P04LogH1_exact : hsum (q11EdgeS002G016082P04LogY ^ 2) 1 5 = q11EdgeS002G016082P04LogH1 := by
  have hBridge1 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt2 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge6 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge8 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P04LogH1 = N3.frac (9606335956873796897329688693623812635852799854283524162338745885993715742020322349358738244483) (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P04LogH2 = N3.frac (108367091402996259622324388021877990044523266768413881874445866188591712) (527919549351839901667609245842704638089048768185577588281087476695464785) := rfl
  have hInt19 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (527919549351839901667609245842704638089048768185577588281087476695464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1916001727294572918169 : Int) * (108367091402996259622324388021877990044523266768413881874445866188591712 : Int) * (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 : Int) = (207631534310029696758981255791276383506937054963050255650600816284677402362878974300327615328 : Int) * 53409867663187405501849 * 527919549351839901667609245842704638089048768185577588281087476695464785 := rfl
  have hBridge23 : ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH2) = N3.frac (207631534310029696758981255791276383506937054963050255650600816284677402362878974300327615328) (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 + (207631534310029696758981255791276383506937054963050255650600816284677402362878974300327615328 : Int) * 3) * (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 : Int) = (9606335956873796897329688693623812635852799854283524162338745885993715742020322349358738244483 : Int) * 3 * 28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH2)) = N3.frac (9606335956873796897329688693623812635852799854283524162338745885993715742020322349358738244483) (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9606335956873796897329688693623812635852799854283524162338745885993715742020322349358738244483 : Int) * 28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 = (9606335956873796897329688693623812635852799854283524162338745885993715742020322349358738244483 : Int) * 28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH2)) = q11EdgeS002G016082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 1 4 q11EdgeS002G016082P04LogH2 q11EdgeS002G016082P04LogH1 q11EdgeS002G016082P04LogH2_exact hBridge32
theorem q11EdgeS002G016082P04LogH0_exact : hsum (q11EdgeS002G016082P04LogY ^ 2) 0 6 = q11EdgeS002G016082P04LogH0 := by
  have hBridge1 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt2 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge6 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge8 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P04LogH0 = N3.frac (1524356434529977177632846355152910583560894885037601235061944637682082797317666034820711853827319753517888507292134412) (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P04LogH1 = N3.frac (9606335956873796897329688693623812635852799854283524162338745885993715742020322349358738244483) (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465) := rfl
  have hInt19 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1916001727294572918169 : Int) * (9606335956873796897329688693623812635852799854283524162338745885993715742020322349358738244483 : Int) * (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 : Int) = (18405756286342158792059032511853023380779478510243435649692661163775650136390936320990439349123029652658181474711627 : Int) * 53409867663187405501849 * 28196113267691301601712122313497608757037588397961421720064435209127115018972330125175231887465 := rfl
  have hBridge23 : ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH1) = N3.frac (18405756286342158792059032511853023380779478510243435649692661163775650136390936320990439349123029652658181474711627) (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 + (18405756286342158792059032511853023380779478510243435649692661163775650136390936320990439349123029652658181474711627 : Int) * 1) * (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 : Int) = (1524356434529977177632846355152910583560894885037601235061944637682082797317666034820711853827319753517888507292134412 : Int) * 1 * 1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH1)) = N3.frac (1524356434529977177632846355152910583560894885037601235061944637682082797317666034820711853827319753517888507292134412) (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1524356434529977177632846355152910583560894885037601235061944637682082797317666034820711853827319753517888507292134412 : Int) * 1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 = (1524356434529977177632846355152910583560894885037601235061944637682082797317666034820711853827319753517888507292134412 : Int) * 1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P04LogY ^ 2) * q11EdgeS002G016082P04LogH1)) = q11EdgeS002G016082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 0 5 q11EdgeS002G016082P04LogH1 q11EdgeS002G016082P04LogH0 q11EdgeS002G016082P04LogH1_exact hBridge32
theorem q11EdgeS002G016082P04LogP0_exact : (q11EdgeS002G016082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P04LogP0 := by
  have hBridge1 : q11EdgeS002G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082P04LogP1_exact : (q11EdgeS002G016082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P04LogP1 := by
  have hBridge1 : q11EdgeS002G016082P04LogP1 = N3.frac (1916001727294572918169) (53409867663187405501849) := rfl
  have hBridge2 : q11EdgeS002G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt4 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge8 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge10 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1916001727294572918169 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 1 * 53409867663187405501849 := rfl
  have hBridge15 : (q11EdgeS002G016082P04LogP0 * (q11EdgeS002G016082P04LogY ^ 2)) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1916001727294572918169 : Int) * 53409867663187405501849 = (1916001727294572918169 : Int) * 53409867663187405501849 := rfl
  have hBridge19 : (q11EdgeS002G016082P04LogP0 * (q11EdgeS002G016082P04LogY ^ 2)) = q11EdgeS002G016082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 0 q11EdgeS002G016082P04LogP0 q11EdgeS002G016082P04LogP1 q11EdgeS002G016082P04LogP0_exact hBridge19
theorem q11EdgeS002G016082P04LogP2_exact : (q11EdgeS002G016082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P04LogP2 := by
  have hBridge1 : q11EdgeS002G016082P04LogP2 = N3.frac (3671062618995786968965240559844600370312561) (2852613963799191687675181504439897275542418801) := rfl
  have hBridge2 : q11EdgeS002G016082P04LogP1 = N3.frac (1916001727294572918169) (53409867663187405501849) := rfl
  have hBridge3 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt4 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge8 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge10 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge9.trans hBridge8
  have hInt11 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2852613963799191687675181504439897275542418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1916001727294572918169 : Int) * (1916001727294572918169 : Int) * (2852613963799191687675181504439897275542418801 : Int) = (3671062618995786968965240559844600370312561 : Int) * 53409867663187405501849 * 53409867663187405501849 := rfl
  have hBridge15 : (q11EdgeS002G016082P04LogP1 * (q11EdgeS002G016082P04LogY ^ 2)) = N3.frac (3671062618995786968965240559844600370312561) (2852613963799191687675181504439897275542418801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2852613963799191687675181504439897275542418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2852613963799191687675181504439897275542418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3671062618995786968965240559844600370312561 : Int) * 2852613963799191687675181504439897275542418801 = (3671062618995786968965240559844600370312561 : Int) * 2852613963799191687675181504439897275542418801 := rfl
  have hBridge19 : (q11EdgeS002G016082P04LogP1 * (q11EdgeS002G016082P04LogY ^ 2)) = q11EdgeS002G016082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 1 q11EdgeS002G016082P04LogP1 q11EdgeS002G016082P04LogP2 q11EdgeS002G016082P04LogP1_exact hBridge19
theorem q11EdgeS002G016082P04LogP3_exact : (q11EdgeS002G016082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P04LogP3 := by
  have hBridge1 : q11EdgeS002G016082P04LogP3 = N3.frac (7033762319002466466720217095397455511184209618033436128405820809) (152357734300675296296568324918529477081976556474914166892088737863049) := rfl
  have hBridge2 : q11EdgeS002G016082P04LogP2 = N3.frac (3671062618995786968965240559844600370312561) (2852613963799191687675181504439897275542418801) := rfl
  have hBridge3 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt4 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge8 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge10 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge9.trans hBridge8
  have hInt11 : (2852613963799191687675181504439897275542418801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152357734300675296296568324918529477081976556474914166892088737863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3671062618995786968965240559844600370312561 : Int) * (1916001727294572918169 : Int) * (152357734300675296296568324918529477081976556474914166892088737863049 : Int) = (7033762319002466466720217095397455511184209618033436128405820809 : Int) * 2852613963799191687675181504439897275542418801 * 53409867663187405501849 := rfl
  have hBridge15 : (q11EdgeS002G016082P04LogP2 * (q11EdgeS002G016082P04LogY ^ 2)) = N3.frac (7033762319002466466720217095397455511184209618033436128405820809) (152357734300675296296568324918529477081976556474914166892088737863049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152357734300675296296568324918529477081976556474914166892088737863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152357734300675296296568324918529477081976556474914166892088737863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7033762319002466466720217095397455511184209618033436128405820809 : Int) * 152357734300675296296568324918529477081976556474914166892088737863049 = (7033762319002466466720217095397455511184209618033436128405820809 : Int) * 152357734300675296296568324918529477081976556474914166892088737863049 := rfl
  have hBridge19 : (q11EdgeS002G016082P04LogP2 * (q11EdgeS002G016082P04LogY ^ 2)) = q11EdgeS002G016082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 2 q11EdgeS002G016082P04LogP2 q11EdgeS002G016082P04LogP3 q11EdgeS002G016082P04LogP2_exact hBridge19
theorem q11EdgeS002G016082P04LogP4_exact : (q11EdgeS002G016082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P04LogP4 := by
  have hBridge1 : q11EdgeS002G016082P04LogP4 = N3.frac (13476700752588206559511233208806789583095042972108958209867652554255313172592834378721) (8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601) := rfl
  have hBridge2 : q11EdgeS002G016082P04LogP3 = N3.frac (7033762319002466466720217095397455511184209618033436128405820809) (152357734300675296296568324918529477081976556474914166892088737863049) := rfl
  have hBridge3 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt4 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge8 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge10 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge9.trans hBridge8
  have hInt11 : (152357734300675296296568324918529477081976556474914166892088737863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7033762319002466466720217095397455511184209618033436128405820809 : Int) * (1916001727294572918169 : Int) * (8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601 : Int) = (13476700752588206559511233208806789583095042972108958209867652554255313172592834378721 : Int) * 152357734300675296296568324918529477081976556474914166892088737863049 * 53409867663187405501849 := rfl
  have hBridge15 : (q11EdgeS002G016082P04LogP3 * (q11EdgeS002G016082P04LogY ^ 2)) = N3.frac (13476700752588206559511233208806789583095042972108958209867652554255313172592834378721) (8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13476700752588206559511233208806789583095042972108958209867652554255313172592834378721 : Int) * 8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601 = (13476700752588206559511233208806789583095042972108958209867652554255313172592834378721 : Int) * 8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601 := rfl
  have hBridge19 : (q11EdgeS002G016082P04LogP3 * (q11EdgeS002G016082P04LogY ^ 2)) = q11EdgeS002G016082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 3 q11EdgeS002G016082P04LogP3 q11EdgeS002G016082P04LogP4 q11EdgeS002G016082P04LogP3_exact hBridge19
theorem q11EdgeS002G016082P04LogP5_exact : (q11EdgeS002G016082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P04LogP5 := by
  have hBridge1 : q11EdgeS002G016082P04LogP5 = N3.frac (25821381920191074555836517589782931979189830057692634481449841431496325981798493937378064826165751087881849) (434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249) := rfl
  have hBridge2 : q11EdgeS002G016082P04LogP4 = N3.frac (13476700752588206559511233208806789583095042972108958209867652554255313172592834378721) (8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601) := rfl
  have hBridge3 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt4 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge8 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge10 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge9.trans hBridge8
  have hInt11 : (8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13476700752588206559511233208806789583095042972108958209867652554255313172592834378721 : Int) * (1916001727294572918169 : Int) * (434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249 : Int) = (25821381920191074555836517589782931979189830057692634481449841431496325981798493937378064826165751087881849 : Int) * 8137406426462136104390222889898299785580833592485258793669389670743756138231552705678277601 * 53409867663187405501849 := rfl
  have hBridge15 : (q11EdgeS002G016082P04LogP4 * (q11EdgeS002G016082P04LogY ^ 2)) = N3.frac (25821381920191074555836517589782931979189830057692634481449841431496325981798493937378064826165751087881849) (434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25821381920191074555836517589782931979189830057692634481449841431496325981798493937378064826165751087881849 : Int) * 434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249 = (25821381920191074555836517589782931979189830057692634481449841431496325981798493937378064826165751087881849 : Int) * 434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249 := rfl
  have hBridge19 : (q11EdgeS002G016082P04LogP4 * (q11EdgeS002G016082P04LogY ^ 2)) = q11EdgeS002G016082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 4 q11EdgeS002G016082P04LogP4 q11EdgeS002G016082P04LogP5 q11EdgeS002G016082P04LogP4_exact hBridge19
theorem q11EdgeS002G016082P04LogP6_exact : (q11EdgeS002G016082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P04LogP6 := by
  have hBridge1 : q11EdgeS002G016082P04LogP6 = N3.frac (49473812360218954842355467125670583744568299183754376322139354612681264663759078002675878396914245173087452461194265633017414481) (23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401) := rfl
  have hBridge2 : q11EdgeS002G016082P04LogP5 = N3.frac (25821381920191074555836517589782931979189830057692634481449841431496325981798493937378064826165751087881849) (434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249) := rfl
  have hBridge3 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hInt4 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge8 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge10 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge9.trans hBridge8
  have hInt11 : (434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25821381920191074555836517589782931979189830057692634481449841431496325981798493937378064826165751087881849 : Int) * (1916001727294572918169 : Int) * (23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401 : Int) = (49473812360218954842355467125670583744568299183754376322139354612681264663759078002675878396914245173087452461194265633017414481 : Int) * 434617800358913425350876572190781402649383955707751168661544581967765410441926435353454953673361247868753340784249 * 53409867663187405501849 := rfl
  have hBridge15 : (q11EdgeS002G016082P04LogP5 * (q11EdgeS002G016082P04LogY ^ 2)) = N3.frac (49473812360218954842355467125670583744568299183754376322139354612681264663759078002675878396914245173087452461194265633017414481) (23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49473812360218954842355467125670583744568299183754376322139354612681264663759078002675878396914245173087452461194265633017414481 : Int) * 23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401 = (49473812360218954842355467125670583744568299183754376322139354612681264663759078002675878396914245173087452461194265633017414481 : Int) * 23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401 := rfl
  have hBridge19 : (q11EdgeS002G016082P04LogP5 * (q11EdgeS002G016082P04LogY ^ 2)) = q11EdgeS002G016082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04LogY ^ 2) 5 q11EdgeS002G016082P04LogP5 q11EdgeS002G016082P04LogP6 q11EdgeS002G016082P04LogP5_exact hBridge19
def q11EdgeS002G016082P04LogPositive : QI := ⟨((551327171695 : Rat) / 549755813888), ((551327172617 : Rat) / 549755813888)⟩
theorem q11EdgeS002G016082P04LogPositive_exact : logPos q11EdgeS002G016082P04LogArgument q11EdgeS002G016082P04LogK = q11EdgeS002G016082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082P04LogArgument q11EdgeS002G016082P04LogK q11EdgeS002G016082P04LogDown q11EdgeS002G016082P04LogUp q11EdgeS002G016082P04LogY q11EdgeS002G016082P04LogH0 q11EdgeS002G016082P04LogP6 q11EdgeS002G016082P04LogPositive
    q11EdgeS002G016082P04LogDown_exact q11EdgeS002G016082P04LogUp_exact q11EdgeS002G016082P04LogY_exact q11EdgeS002G016082P04LogH0_exact q11EdgeS002G016082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P04LogDown = N3.frac (93666796485) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G016082P04LogUp = N3.frac (749334371881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082P04LogY = N3.frac (-43772156987) (231105749957) := rfl
  have hBridge7 : q11EdgeS002G016082P04LogH0 = N3.frac (1524356434529977177632846355152910583560894885037601235061944637682082797317666034820711853827319753517888507292134412) (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785) := rfl
  have hBridge8 : q11EdgeS002G016082P04LogP6 = N3.frac (49473812360218954842355467125670583744568299183754376322139354612681264663759078002675878396914245173087452461194265633017414481) (23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (93666796485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93666796484 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (231105749957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231105749956 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-43772156987 : Int) * 1 < (0 : Int) * 231105749957 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43772156986 rfl
  have hBridge16 : q11EdgeS002G016082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082P04LogY) = N3.frac (43772156987) (231105749957) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-43772156987) (231105749957))
  have hInt18 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-43772156987 : Int) * (1524356434529977177632846355152910583560894885037601235061944637682082797317666034820711853827319753517888507292134412 : Int) * (348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 : Int) = (-66724369156389748576872135705403958453601272382071198659036529350122964001320980184610007664821237040431161253954401752368936644 : Int) * 231105749957 * 1505950678243635018840787322641057560180115406527357799412251976518307147181275098499721414478196723865230325817422785 := rfl
  have hBridge22 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0) = N3.frac (-66724369156389748576872135705403958453601272382071198659036529350122964001320980184610007664821237040431161253954401752368936644) (348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-66724369156389748576872135705403958453601272382071198659036529350122964001320980184610007664821237040431161253954401752368936644 : Int) * (348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 : Int) = (-133448738312779497153744271410807916907202544764142397318073058700245928002641960369220015329642474080862322507908803504737873288 : Int) * 1 * 348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) = N3.frac (-133448738312779497153744271410807916907202544764142397318073058700245928002641960369220015329642474080862322507908803504737873288) (348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5364629856462701018276178563721075371731830372385813617032993139636680913241525532362393086210492682922200705934042404632209541216785370202983964757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43772156987 : Int) * (49473812360218954842355467125670583744568299183754376322139354612681264663759078002675878396914245173087452461194265633017414481 : Int) * (5364629856462701018276178563721075371731830372385813617032993139636680913241525532362393086210492682922200705934042404632209541216785370202983964757 : Int) = (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747 : Int) * 231105749957 * 23212879201235169717453117724554925326988584928961407359956788855815239707543325251694326394013773858351828034755392326355754503079576401 := rfl
  have hBridge32 : ((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) = N3.frac (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747) (5364629856462701018276178563721075371731830372385813617032993139636680913241525532362393086210492682922200705934042404632209541216785370202983964757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (231105749957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-43772156987 : Int) * (-43772156987 : Int) * (53409867663187405501849 : Int) = (1916001727294572918169 : Int) * 231105749957 * 231105749957 := rfl
  have hBridge37 : (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) = N3.frac (1916001727294572918169) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082P04LogY ^ 2) = (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogY) := pow_two q11EdgeS002G016082P04LogY
  have hBridge39 : (q11EdgeS002G016082P04LogY ^ 2) = N3.frac (1916001727294572918169) (53409867663187405501849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 53409867663187405501849 - (1916001727294572918169 : Int) * 1) * (53409867663187405501849 : Int) = (51493865935892832583680 : Int) * 1 * 53409867663187405501849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2)) = N3.frac (51493865935892832583680) (53409867663187405501849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5364629856462701018276178563721075371731830372385813617032993139636680913241525532362393086210492682922200705934042404632209541216785370202983964757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53409867663187405501849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5172181522081915902996423017648702962942575135285883745063988656121289489381522520400542513462816989262458328369648552934349712376613491934746378240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51493865935892832583680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747 : Int) * 53409867663187405501849 * (5172181522081915902996423017648702962942575135285883745063988656121289489381522520400542513462816989262458328369648552934349712376613491934746378240 : Int) = (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747 : Int) * 5364629856462701018276178563721075371731830372385813617032993139636680913241525532362393086210492682922200705934042404632209541216785370202983964757 * (51493865935892832583680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))) = N3.frac (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747) (5172181522081915902996423017648702962942575135285883745063988656121289489381522520400542513462816989262458328369648552934349712376613491934746378240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5172181522081915902996423017648702962942575135285883745063988656121289489381522520400542513462816989262458328369648552934349712376613491934746378240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2586090761040957951498211508824351481471287567642941872531994328060644744690761260200271256731408494631229164184824276467174856188306745967373189120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747 : Int) * (2586090761040957951498211508824351481471287567642941872531994328060644744690761260200271256731408494631229164184824276467174856188306745967373189120 : Int) = (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747 : Int) * 1 * 5172181522081915902996423017648702962942575135285883745063988656121289489381522520400542513462816989262458328369648552934349712376613491934746378240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2)))) = N3.frac (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747) (2586090761040957951498211508824351481471287567642941872531994328060644744690761260200271256731408494631229164184824276467174856188306745967373189120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G016082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G016082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G016082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((749334371881 : Int) * 137438953472 - (93666796485 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G016082P04LogUp - q11EdgeS002G016082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749334371880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93666796485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (749334371880 : Int) = (1 : Int) * 1099511627776 * (93666796485 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082P04LogUp - q11EdgeS002G016082P04LogDown) / q11EdgeS002G016082P04LogDown) = N3.frac (1) (749334371880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2586090761040957951498211508824351481471287567642941872531994328060644744690761260200271256731408494631229164184824276467174856188306745967373189120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (119477393160092257359217371707685038443973485625103914510978137956401787204713170221252532060991072451962787385338881572783478355899771663692641337344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-133448738312779497153744271410807916907202544764142397318073058700245928002641960369220015329642474080862322507908803504737873288 : Int) * 2586090761040957951498211508824351481471287567642941872531994328060644744690761260200271256731408494631229164184824276467174856188306745967373189120 - (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747 : Int) * 348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245) * (119477393160092257359217371707685038443973485625103914510978137956401787204713170221252532060991072451962787385338881572783478355899771663692641337344 : Int) = (-45811943033331673276067135714154339869280211205721308903095465043866819136468508731657336714471123098939911183757999832284037465127195834516165726377 : Int) * 348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 * 2586090761040957951498211508824351481471287567642941872531994328060644744690761260200271256731408494631229164184824276467174856188306745967373189120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))))) = N3.frac (-45811943033331673276067135714154339869280211205721308903095465043866819136468508731657336714471123098939911183757999832284037465127195834516165726377) (119477393160092257359217371707685038443973485625103914510978137956401787204713170221252532060991072451962787385338881572783478355899771663692641337344) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (119477393160092257359217371707685038443973485625103914510978137956401787204713170221252532060991072451962787385338881572783478355899771663692641337344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-45811943033331673276067135714154339869280211205721308903095465043866819136468508731657336714471123098939911183757999832284037465127195834516165726377 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 119477393160092257359217371707685038443973485625103914510978137956401787204713170221252532060991072451962787385338881572783478355899771663692641337344) * (56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 : Int) = (57134100621132093402582758724584069546521095734827933050146728437256833916657136034209640435194232692689985970494448701706102840511636322035026510437915047020998723 : Int) * 119477393160092257359217371707685038443973485625103914510978137956401787204713170221252532060991072451962787385338881572783478355899771663692641337344 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))))) + ((q11EdgeS002G016082P04LogK : Rat) * L2.lo)) = N3.frac (57134100621132093402582758724584069546521095734827933050146728437256833916657136034209640435194232692689985970494448701706102840511636322035026510437915047020998723) (56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2586090761040957951498211508824351481471287567642941872531994328060644744690761260200271256731408494631229164184824276467174856188306745967373189120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-133448738312779497153744271410807916907202544764142397318073058700245928002641960369220015329642474080862322507908803504737873288 : Int) * 2586090761040957951498211508824351481471287567642941872531994328060644744690761260200271256731408494631229164184824276467174856188306745967373189120 + (2165575481376885085052647343882570449315173900414880520420959513797146897855758131879506955267852236092990956611294920792617197167179128747 : Int) * 348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245) * (597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720 : Int) = (-229059714166162493984214769276448626472653508444996202523802524784850800308060676848926426644023402160951822843828177207001933919446834081344071150771 : Int) * 348033860893748074590987978979299733365030231024314957270841666847518926989401760266307163048556491693854494244574951784364570245 * 2586090761040957951498211508824351481471287567642941872531994328060644744690761260200271256731408494631229164184824276467174856188306745967373189120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))))) = N3.frac (-229059714166162493984214769276448626472653508444996202523802524784850800308060676848926426644023402160951822843828177207001933919446834081344071150771) (597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749334371880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-229059714166162493984214769276448626472653508444996202523802524784850800308060676848926426644023402160951822843828177207001933919446834081344071150771 : Int) * 749334371880 + (1 : Int) * 597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720) * (597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720 : Int) = (-229059714165365270490647163243791953434762720276577895925242120879633785708858425536840830751250804019093641621516923501954963443001701988894273973427 : Int) * 597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720 * 749334371880 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))))) + ((q11EdgeS002G016082P04LogUp - q11EdgeS002G016082P04LogDown) / q11EdgeS002G016082P04LogDown)) = N3.frac (-229059714165365270490647163243791953434762720276577895925242120879633785708858425536840830751250804019093641621516923501954963443001701988894273973427) (597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-229059714165365270490647163243791953434762720276577895925242120879633785708858425536840830751250804019093641621516923501954963443001701988894273973427 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720) * (56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 : Int) = (57134100716622844277186343897101909787498431614068493483980321729107052605487883590992350576676771219016970339570508651961005847683998268085135366831442813881667517 : Int) * 597386965800461286796086858538425192219867428125519572554890689782008936023565851106262660304955362259813936926694407863917391779498858318463206686720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))))) + ((q11EdgeS002G016082P04LogUp - q11EdgeS002G016082P04LogDown) / q11EdgeS002G016082P04LogDown)) + ((q11EdgeS002G016082P04LogK : Rat) * L2.hi)) = N3.frac (57134100716622844277186343897101909787498431614068493483980321729107052605487883590992350576676771219016970339570508651961005847683998268085135366831442813881667517) (56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1102654343390 : Int) * 56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 ≤ (57134100621132093402582758724584069546521095734827933050146728437256833916657136034209640435194232692689985970494448701706102840511636322035026510437915047020998723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28038884794770306409817139228738381525558226072937769787972014708823408842980624657235071889476959698777223455009900757172297640971404677162947937661885578947330048 rfl
  have hInt115 : (57134100621132093402582758724584069546521095734827933050146728437256833916657136034209640435194232692689985970494448701706102840511636322035026510437915047020998723 : Int) * 1099511627776 < ((1102654343390 : Int)+1) * 56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28932375829205570092800397176674787593310356473822748529716993029481581546229680662194579399981826527477615195378283586539306647081999016843324062338114421052669951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))))) + ((q11EdgeS002G016082P04LogK : Rat) * L2.lo))) = N3.frac (1102654343390) 1099511627776 := root129_rdn_cert (1102654343390 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1102654345234 : Int)-1) * 56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 < (57134100716622844277186343897101909787498431614068493483980321729107052605487883590992350576676771219016970339570508651961005847683998268085135366831442813881667517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23196486495113503846245847809174365158437361680177414520518938350597797845480538142636942379348758787236623846916146837766681058742678978845191709690060661894152191 rfl
  have hInt119 : (57134100716622844277186343897101909787498431614068493483980321729107052605487883590992350576676771219016970339570508651961005847683998268085135366831442813881667517 : Int) * 1099511627776 ≤ (1102654345234 : Int) * 56971260623975876502617536405413169118868582546760518317689007738304990389210305319429651289458786226254838650388184343711604288053403694006272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33774774128862372656371688596238803960431220866583103797170069387707192543729767176792708910110027439018214803472037505944923229310724715161080290309939338105847808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))))) + ((q11EdgeS002G016082P04LogUp - q11EdgeS002G016082P04LogDown) / q11EdgeS002G016082P04LogDown)) + ((q11EdgeS002G016082P04LogK : Rat) * L2.hi))) = N3.frac (1102654345234) 1099511627776 := root129_rup_cert (1102654345234 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082P04LogPositive.lo = N3.frac (551327171695) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G016082P04LogPositive.hi = N3.frac (551327172617) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1102654343390 : Int) * 549755813888 = (551327171695 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))))) + ((q11EdgeS002G016082P04LogK : Rat) * L2.lo))) = q11EdgeS002G016082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1102654345234 : Int) * 549755813888 = (551327172617 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082P04LogY * q11EdgeS002G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P04LogY) * q11EdgeS002G016082P04LogP6) / ((1 : Rat) - (q11EdgeS002G016082P04LogY ^ 2))))) + ((q11EdgeS002G016082P04LogUp - q11EdgeS002G016082P04LogDown) / q11EdgeS002G016082P04LogDown)) + ((q11EdgeS002G016082P04LogK : Rat) * L2.hi))) = q11EdgeS002G016082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082P04LogValue : QI := ⟨((551327171695 : Rat) / 549755813888), ((551327172617 : Rat) / 549755813888)⟩
theorem q11EdgeS002G016082P04LogValue_exact : logI q11EdgeS002G016082P04LogArgument = q11EdgeS002G016082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082P04LogArgument q11EdgeS002G016082P04LogK q11EdgeS002G016082P04LogPositive q11EdgeS002G016082P04LogValue q11EdgeS002G016082P04LogK_exact q11EdgeS002G016082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P04LogArgument = N3.frac (16822033636433656254699965213483195129081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (16822033636433656254699965213483195129081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16822033636433656254699965213483195129080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P04LogPositive.lo = N3.frac (551327171695) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G016082P04LogPositive.hi = N3.frac (551327172617) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G016082P04LogValue.lo = N3.frac (551327171695) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G016082P04LogValue.hi = N3.frac (551327172617) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (551327171695 : Int) * 549755813888 = (551327171695 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G016082P04LogPositive.lo = q11EdgeS002G016082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (551327172617 : Int) * 549755813888 = (551327172617 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G016082P04LogPositive.hi = q11EdgeS002G016082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082P04AtanMagnitude : Rat := ((129019570070430284491 : Rat) / 13265902731250000000)
def q11EdgeS002G016082P04AtanReduced : Rat := ((13265902731250000000 : Rat) / 129019570070430284491)
def q11EdgeS002G016082P04AtanRatio : Rat := ((13265902731250000000 : Rat) / 129019570070430284491)
def q11EdgeS002G016082P04AtanDown : Rat := ((56526363783 : Rat) / 549755813888)
def q11EdgeS002G016082P04AtanUp : Rat := ((113052727567 : Rat) / 1099511627776)
def q11EdgeS002G016082P04AtanIndex : Nat := 0
theorem q11EdgeS002G016082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082P04AtanArgument = q11EdgeS002G016082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082P04AtanArgument = N3.frac (129019570070430284491) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (129019570070430284491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129019570070430284491 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082P04AtanMagnitude = N3.frac (129019570070430284491) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129019570070430284491 : Int) * 13265902731250000000 = (129019570070430284491 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082P04AtanArgument = q11EdgeS002G016082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082P04AtanMagnitude = q11EdgeS002G016082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G016082P04AtanMagnitude = N3.frac (129019570070430284491) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (129019570070430284491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115753667339180284490 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (129019570070430284491 : Int) = (13265902731250000000 : Int) * 1 * (129019570070430284491 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082P04AtanMagnitude) = N3.frac (13265902731250000000) (129019570070430284491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082P04AtanReduced = N3.frac (13265902731250000000) (129019570070430284491) := rfl
  have hInt14 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 129019570070430284491 = (13265902731250000000 : Int) * 129019570070430284491 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082P04AtanMagnitude) = q11EdgeS002G016082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082P04AtanIndex_exact : atIdx q11EdgeS002G016082P04AtanReduced = q11EdgeS002G016082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G016082P04AtanReduced = N3.frac (13265902731250000000) (129019570070430284491) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129019570070430284491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129019570070430284490 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 129019570070430284491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22892348220430284490 rfl
  have hBridge13 : q11EdgeS002G016082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082P04AtanIndex]
theorem q11EdgeS002G016082P04AtanRatio_exact : (q11EdgeS002G016082P04AtanReduced - (q11EdgeS002G016082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082P04AtanReduced * ((q11EdgeS002G016082P04AtanIndex : Rat) / 4)) = q11EdgeS002G016082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G016082P04AtanReduced = N3.frac (13265902731250000000) (129019570070430284491) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 129019570070430284491) * (129019570070430284491 : Int) = (13265902731250000000 : Int) * 129019570070430284491 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082P04AtanReduced - ((q11EdgeS002G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (129019570070430284491) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129019570070430284491 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082P04AtanReduced * ((q11EdgeS002G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082P04AtanReduced * ((q11EdgeS002G016082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (129019570070430284491 : Int) = (13265902731250000000 : Int) * 129019570070430284491 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P04AtanReduced - ((q11EdgeS002G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P04AtanReduced * ((q11EdgeS002G016082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (129019570070430284491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082P04AtanRatio = N3.frac (13265902731250000000) (129019570070430284491) := rfl
  have hInt35 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129019570070430284491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 129019570070430284491 = (13265902731250000000 : Int) * 129019570070430284491 := rfl
  have hBridge38 : ((q11EdgeS002G016082P04AtanReduced - ((q11EdgeS002G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P04AtanReduced * ((q11EdgeS002G016082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082P04AtanDown_exact : rdn q11EdgeS002G016082P04AtanRatio = q11EdgeS002G016082P04AtanDown := by
  have hBridge1 : q11EdgeS002G016082P04AtanRatio = N3.frac (13265902731250000000) (129019570070430284491) := rfl
  have hInt2 : 0 < (129019570070430284491 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113052727566 : Int) * 129019570070430284491 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99969378243102021094 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((113052727566 : Int)+1) * 129019570070430284491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29050191827328263396 rfl
  have hBridge5 : (rdn q11EdgeS002G016082P04AtanRatio) = N3.frac (113052727566) 1099511627776 := root129_rdn_cert (113052727566 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113052727566 : Int) * 549755813888 = (56526363783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082P04AtanRatio) = q11EdgeS002G016082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082P04AtanUp_exact : rup q11EdgeS002G016082P04AtanRatio = q11EdgeS002G016082P04AtanUp := by
  have hBridge1 : q11EdgeS002G016082P04AtanRatio = N3.frac (13265902731250000000) (129019570070430284491) := rfl
  have hInt2 : 0 < (129019570070430284491 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113052727567 : Int)-1) * 129019570070430284491 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99969378243102021093 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (113052727567 : Int) * 129019570070430284491 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29050191827328263397 rfl
  have hBridge5 : (rup q11EdgeS002G016082P04AtanRatio) = N3.frac (113052727567) 1099511627776 := root129_rup_cert (113052727567 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P04AtanUp = N3.frac (113052727567) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113052727567 : Int) * 1099511627776 = (113052727567 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082P04AtanRatio) = q11EdgeS002G016082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082P04AtanH0 : Rat := ((967465601437235152042957980706390480325081127127692444344726685961010506077226185400573764705745700034473411909800243213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G016082P04AtanH1 : Rat := ((3192100210665488069088414370833161310958729634017378011314394681451534077155881606519482984927529 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G016082P04AtanH2 : Rat := ((2109816176491376967710677222956821126671005459453862667368036590663246893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G016082P04AtanH3 : Rat := ((996591751085914988117303426058442041024870544295 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G016082P04AtanH4 : Rat := ((3295788935717477743802183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G016082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P04AtanP1 : Rat := ((3195229802528054071089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G016082P04AtanP2 : Rat := ((10209493490963467414300839890749666665645921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G016082P04AtanP3 : Rat := ((32621677871042653377089830213646909774540147833901686761836877969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G016082P04AtanP4 : Rat := ((104233757342025408689191384990701612344391826556398607666057759414758053109264143938241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G016082P04AtanP5 : Rat := ((333050807888716952794293529451151830568058168587112266536776485175694094376600263013779896405924641439614449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G016082P04AtanP6 : Rat := ((1064173867122073942096071284629922364852245293430799218565861681929223862323383295789526612088297730497353457046140101552997564961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G016082P04AtanH6_exact : hsum (-q11EdgeS002G016082P04AtanDown ^ 2) 6 0 = q11EdgeS002G016082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge8 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (-3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082P04AtanH5_exact : hsum (-q11EdgeS002G016082P04AtanDown ^ 2) 5 1 = q11EdgeS002G016082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge8 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (-3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3195229802528054071089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH6)) = q11EdgeS002G016082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P04AtanDown ^ 2) 5 0 q11EdgeS002G016082P04AtanH6 q11EdgeS002G016082P04AtanH5 q11EdgeS002G016082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_358f8c647a9d6bfe : q11EdgeS002G016082P04AtanH4 = N3.frac (3295788935717477743802183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanH4_exact : hsum (-q11EdgeS002G016082P04AtanDown ^ 2) 4 2 = q11EdgeS002G016082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge8 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (-3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P04AtanH4 = N3.frac (3295788935717477743802183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_358f8c647a9d6bfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3195229802528054071089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3195229802528054071089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH5) = N3.frac (-3195229802528054071089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3195229802528054071089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295788935717477743802183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH5)) = N3.frac (3295788935717477743802183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295788935717477743802183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295788935717477743802183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH5)) = q11EdgeS002G016082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P04AtanDown ^ 2) 4 1 q11EdgeS002G016082P04AtanH5 q11EdgeS002G016082P04AtanH4 q11EdgeS002G016082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7b35b0873a0f34de : q11EdgeS002G016082P04AtanH3 = N3.frac (996591751085914988117303426058442041024870544295) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanH3_exact : hsum (-q11EdgeS002G016082P04AtanDown ^ 2) 3 3 = q11EdgeS002G016082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge8 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (-3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P04AtanH3 = N3.frac (996591751085914988117303426058442041024870544295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b35b0873a0f34de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P04AtanH4 = N3.frac (3295788935717477743802183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_358f8c647a9d6bfe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3195229802528054071089 : Int) * (3295788935717477743802183 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1170089225582966878247128062000362141226154143 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH4) = N3.frac (-1170089225582966878247128062000362141226154143) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1170089225582966878247128062000362141226154143 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996591751085914988117303426058442041024870544295 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH4)) = N3.frac (996591751085914988117303426058442041024870544295) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996591751085914988117303426058442041024870544295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996591751085914988117303426058442041024870544295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH4)) = q11EdgeS002G016082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P04AtanDown ^ 2) 3 2 q11EdgeS002G016082P04AtanH4 q11EdgeS002G016082P04AtanH3 q11EdgeS002G016082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_abbe9963c188672b : q11EdgeS002G016082P04AtanH2 = N3.frac (2109816176491376967710677222956821126671005459453862667368036590663246893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanH2_exact : hsum (-q11EdgeS002G016082P04AtanDown ^ 2) 2 4 = q11EdgeS002G016082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge8 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (-3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P04AtanH2 = N3.frac (2109816176491376967710677222956821126671005459453862667368036590663246893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_abbe9963c188672b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P04AtanH3 = N3.frac (996591751085914988117303426058442041024870544295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b35b0873a0f34de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3195229802528054071089 : Int) * (996591751085914988117303426058442041024870544295 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3184339664023335763845516524900542536787220794923278324404174053387255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH3) = N3.frac (-3184339664023335763845516524900542536787220794923278324404174053387255) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3184339664023335763845516524900542536787220794923278324404174053387255 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2109816176491376967710677222956821126671005459453862667368036590663246893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH3)) = N3.frac (2109816176491376967710677222956821126671005459453862667368036590663246893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2109816176491376967710677222956821126671005459453862667368036590663246893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2109816176491376967710677222956821126671005459453862667368036590663246893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH3)) = q11EdgeS002G016082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P04AtanDown ^ 2) 2 3 q11EdgeS002G016082P04AtanH3 q11EdgeS002G016082P04AtanH2 q11EdgeS002G016082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ac15556b6bd13a79 : q11EdgeS002G016082P04AtanH1 = N3.frac (3192100210665488069088414370833161310958729634017378011314394681451534077155881606519482984927529) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanH1_exact : hsum (-q11EdgeS002G016082P04AtanDown ^ 2) 1 5 = q11EdgeS002G016082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge8 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (-3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P04AtanH1 = N3.frac (3192100210665488069088414370833161310958729634017378011314394681451534077155881606519482984927529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac15556b6bd13a79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P04AtanH2 = N3.frac (2109816176491376967710677222956821126671005459453862667368036590663246893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_abbe9963c188672b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3195229802528054071089 : Int) * (2109816176491376967710677222956821126671005459453862667368036590663246893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6741347524981036504491247320297224630997988019352272829591120520783685772969948554495780376477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH2) = N3.frac (-6741347524981036504491247320297224630997988019352272829591120520783685772969948554495780376477) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6741347524981036504491247320297224630997988019352272829591120520783685772969948554495780376477 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3192100210665488069088414370833161310958729634017378011314394681451534077155881606519482984927529 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH2)) = N3.frac (3192100210665488069088414370833161310958729634017378011314394681451534077155881606519482984927529) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3192100210665488069088414370833161310958729634017378011314394681451534077155881606519482984927529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3192100210665488069088414370833161310958729634017378011314394681451534077155881606519482984927529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH2)) = q11EdgeS002G016082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P04AtanDown ^ 2) 1 4 q11EdgeS002G016082P04AtanH2 q11EdgeS002G016082P04AtanH1 q11EdgeS002G016082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_71ee786650706c00 : q11EdgeS002G016082P04AtanH0 = N3.frac (967465601437235152042957980706390480325081127127692444344726685961010506077226185400573764705745700034473411909800243213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanH0_exact : hsum (-q11EdgeS002G016082P04AtanDown ^ 2) 0 6 = q11EdgeS002G016082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge8 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (-3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P04AtanH0 = N3.frac (967465601437235152042957980706390480325081127127692444344726685961010506077226185400573764705745700034473411909800243213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_71ee786650706c00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P04AtanH1 = N3.frac (3192100210665488069088414370833161310958729634017378011314394681451534077155881606519482984927529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac15556b6bd13a79
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3195229802528054071089 : Int) * (3192100210665488069088414370833161310958729634017378011314394681451534077155881606519482984927529 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3399831241924815747597567361148163832083648496576161553519263519604078372465084064673755814618621355001901771359703027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH1) = N3.frac (-3399831241924815747597567361148163832083648496576161553519263519604078372465084064673755814618621355001901771359703027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3399831241924815747597567361148163832083648496576161553519263519604078372465084064673755814618621355001901771359703027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967465601437235152042957980706390480325081127127692444344726685961010506077226185400573764705745700034473411909800243213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH1)) = N3.frac (967465601437235152042957980706390480325081127127692444344726685961010506077226185400573764705745700034473411909800243213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967465601437235152042957980706390480325081127127692444344726685961010506077226185400573764705745700034473411909800243213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967465601437235152042957980706390480325081127127692444344726685961010506077226185400573764705745700034473411909800243213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P04AtanDown ^ 2)) * q11EdgeS002G016082P04AtanH1)) = q11EdgeS002G016082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P04AtanDown ^ 2) 0 5 q11EdgeS002G016082P04AtanH1 q11EdgeS002G016082P04AtanH0 q11EdgeS002G016082P04AtanH1_exact hBridge33
theorem q11EdgeS002G016082P04AtanP0_exact : (q11EdgeS002G016082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ade7357705b7ce83 : q11EdgeS002G016082P04AtanP1 = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanP1_exact : (q11EdgeS002G016082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G016082P04AtanP1 = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ade7357705b7ce83
  have hBridge2 : q11EdgeS002G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge10 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3195229802528054071089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P04AtanP0 * (q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3195229802528054071089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3195229802528054071089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P04AtanP0 * (q11EdgeS002G016082P04AtanDown ^ 2)) = q11EdgeS002G016082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04AtanDown ^ 2) 0 q11EdgeS002G016082P04AtanP0 q11EdgeS002G016082P04AtanP1 q11EdgeS002G016082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a056c6eb7c407ce4 : q11EdgeS002G016082P04AtanP2 = N3.frac (10209493490963467414300839890749666665645921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanP2_exact : (q11EdgeS002G016082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G016082P04AtanP2 = N3.frac (10209493490963467414300839890749666665645921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a056c6eb7c407ce4
  have hBridge2 : q11EdgeS002G016082P04AtanP1 = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ade7357705b7ce83
  have hBridge3 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge10 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3195229802528054071089 : Int) * (3195229802528054071089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10209493490963467414300839890749666665645921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P04AtanP1 * (q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (10209493490963467414300839890749666665645921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10209493490963467414300839890749666665645921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10209493490963467414300839890749666665645921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P04AtanP1 * (q11EdgeS002G016082P04AtanDown ^ 2)) = q11EdgeS002G016082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04AtanDown ^ 2) 1 q11EdgeS002G016082P04AtanP1 q11EdgeS002G016082P04AtanP2 q11EdgeS002G016082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_299c708ae39949d0 : q11EdgeS002G016082P04AtanP3 = N3.frac (32621677871042653377089830213646909774540147833901686761836877969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanP3_exact : (q11EdgeS002G016082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G016082P04AtanP3 = N3.frac (32621677871042653377089830213646909774540147833901686761836877969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_299c708ae39949d0
  have hBridge2 : q11EdgeS002G016082P04AtanP2 = N3.frac (10209493490963467414300839890749666665645921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a056c6eb7c407ce4
  have hBridge3 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge10 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10209493490963467414300839890749666665645921 : Int) * (3195229802528054071089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (32621677871042653377089830213646909774540147833901686761836877969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P04AtanP2 * (q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (32621677871042653377089830213646909774540147833901686761836877969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32621677871042653377089830213646909774540147833901686761836877969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (32621677871042653377089830213646909774540147833901686761836877969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P04AtanP2 * (q11EdgeS002G016082P04AtanDown ^ 2)) = q11EdgeS002G016082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04AtanDown ^ 2) 2 q11EdgeS002G016082P04AtanP2 q11EdgeS002G016082P04AtanP3 q11EdgeS002G016082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d309d8fa0944f03 : q11EdgeS002G016082P04AtanP4 = N3.frac (104233757342025408689191384990701612344391826556398607666057759414758053109264143938241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanP4_exact : (q11EdgeS002G016082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G016082P04AtanP4 = N3.frac (104233757342025408689191384990701612344391826556398607666057759414758053109264143938241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5d309d8fa0944f03
  have hBridge2 : q11EdgeS002G016082P04AtanP3 = N3.frac (32621677871042653377089830213646909774540147833901686761836877969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_299c708ae39949d0
  have hBridge3 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge10 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32621677871042653377089830213646909774540147833901686761836877969 : Int) * (3195229802528054071089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (104233757342025408689191384990701612344391826556398607666057759414758053109264143938241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P04AtanP3 * (q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (104233757342025408689191384990701612344391826556398607666057759414758053109264143938241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104233757342025408689191384990701612344391826556398607666057759414758053109264143938241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (104233757342025408689191384990701612344391826556398607666057759414758053109264143938241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P04AtanP3 * (q11EdgeS002G016082P04AtanDown ^ 2)) = q11EdgeS002G016082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04AtanDown ^ 2) 3 q11EdgeS002G016082P04AtanP3 q11EdgeS002G016082P04AtanP4 q11EdgeS002G016082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_900b4d4ebca6885d : q11EdgeS002G016082P04AtanP5 = N3.frac (333050807888716952794293529451151830568058168587112266536776485175694094376600263013779896405924641439614449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanP5_exact : (q11EdgeS002G016082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G016082P04AtanP5 = N3.frac (333050807888716952794293529451151830568058168587112266536776485175694094376600263013779896405924641439614449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_900b4d4ebca6885d
  have hBridge2 : q11EdgeS002G016082P04AtanP4 = N3.frac (104233757342025408689191384990701612344391826556398607666057759414758053109264143938241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5d309d8fa0944f03
  have hBridge3 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge10 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104233757342025408689191384990701612344391826556398607666057759414758053109264143938241 : Int) * (3195229802528054071089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (333050807888716952794293529451151830568058168587112266536776485175694094376600263013779896405924641439614449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P04AtanP4 * (q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (333050807888716952794293529451151830568058168587112266536776485175694094376600263013779896405924641439614449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333050807888716952794293529451151830568058168587112266536776485175694094376600263013779896405924641439614449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (333050807888716952794293529451151830568058168587112266536776485175694094376600263013779896405924641439614449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P04AtanP4 * (q11EdgeS002G016082P04AtanDown ^ 2)) = q11EdgeS002G016082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04AtanDown ^ 2) 4 q11EdgeS002G016082P04AtanP4 q11EdgeS002G016082P04AtanP5 q11EdgeS002G016082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ca3dea072fc5a89 : q11EdgeS002G016082P04AtanP6 = N3.frac (1064173867122073942096071284629922364852245293430799218565861681929223862323383295789526612088297730497353457046140101552997564961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanP6_exact : (q11EdgeS002G016082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G016082P04AtanP6 = N3.frac (1064173867122073942096071284629922364852245293430799218565861681929223862323383295789526612088297730497353457046140101552997564961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0ca3dea072fc5a89
  have hBridge2 : q11EdgeS002G016082P04AtanP5 = N3.frac (333050807888716952794293529451151830568058168587112266536776485175694094376600263013779896405924641439614449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_900b4d4ebca6885d
  have hBridge3 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56526363783 : Int) * (56526363783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3195229802528054071089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P04AtanDown ^ 2) = (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanDown) := pow_two q11EdgeS002G016082P04AtanDown
  have hBridge10 : (q11EdgeS002G016082P04AtanDown ^ 2) = N3.frac (3195229802528054071089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (333050807888716952794293529451151830568058168587112266536776485175694094376600263013779896405924641439614449 : Int) * (3195229802528054071089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1064173867122073942096071284629922364852245293430799218565861681929223862323383295789526612088297730497353457046140101552997564961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P04AtanP5 * (q11EdgeS002G016082P04AtanDown ^ 2)) = N3.frac (1064173867122073942096071284629922364852245293430799218565861681929223862323383295789526612088297730497353457046140101552997564961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1064173867122073942096071284629922364852245293430799218565861681929223862323383295789526612088297730497353457046140101552997564961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1064173867122073942096071284629922364852245293430799218565861681929223862323383295789526612088297730497353457046140101552997564961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P04AtanP5 * (q11EdgeS002G016082P04AtanDown ^ 2)) = q11EdgeS002G016082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P04AtanDown ^ 2) 5 q11EdgeS002G016082P04AtanP5 q11EdgeS002G016082P04AtanP6 q11EdgeS002G016082P04AtanP5_exact hBridge19
def q11EdgeS002G016082P04AtanSeries : QI := ⟨((214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Rat) / (5005 * 2 ^ 507)), ((214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G016082P04AtanShifted : QI := ⟨((214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Rat) / (5005 * 2 ^ 507)), ((214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G016082P04AtanPositive : QI := ⟨((58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469 : Rat) / (95462799072265625 * 2 ^ 507)), ((58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G016082P04AtanValue : QI := ⟨((1614451993019 : Rat) / 1099511627776), ((1614451993021 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b6a22be0932c81fa : q11EdgeS002G016082P04AtanSeries.lo = N3.frac (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83653963bd756f0e : q11EdgeS002G016082P04AtanSeries.hi = N3.frac (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanSeries_exact : atser q11EdgeS002G016082P04AtanRatio = q11EdgeS002G016082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082P04AtanRatio q11EdgeS002G016082P04AtanDown q11EdgeS002G016082P04AtanUp q11EdgeS002G016082P04AtanH0 q11EdgeS002G016082P04AtanP6 q11EdgeS002G016082P04AtanSeries
    q11EdgeS002G016082P04AtanDown_exact q11EdgeS002G016082P04AtanUp_exact q11EdgeS002G016082P04AtanH0_exact q11EdgeS002G016082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P04AtanDown = N3.frac (56526363783) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G016082P04AtanUp = N3.frac (113052727567) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082P04AtanH0 = N3.frac (967465601437235152042957980706390480325081127127692444344726685961010506077226185400573764705745700034473411909800243213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_71ee786650706c00
  have hBridge7 : q11EdgeS002G016082P04AtanP6 = N3.frac (1064173867122073942096071284629922364852245293430799218565861681929223862323383295789526612088297730497353457046140101552997564961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0ca3dea072fc5a89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (56526363783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56526363783 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (56526363783 : Int) * (967465601437235152042957980706390480325081127127692444344726685961010506077226185400573764705745700034473411909800243213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (54687312534380041846095558460792523603703639891007613002370501708340078820806219647526236200682827390436639722454573330719914754779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanH0) = N3.frac (54687312534380041846095558460792523603703639891007613002370501708340078820806219647526236200682827390436639722454573330719914754779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56526363783 : Int) * (1064173867122073942096071284629922364852245293430799218565861681929223862323383295789526612088297730497353457046140101552997564961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (60153879141304254920347402970091128122685670500818936765086024977591545300535871765144273476262642831306695031722779996369303611098660207463 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanP6) = N3.frac (60153879141304254920347402970091128122685670500818936765086024977591545300535871765144273476262642831306695031722779996369303611098660207463) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (60153879141304254920347402970091128122685670500818936765086024977591545300535871765144273476262642831306695031722779996369303611098660207463 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (60153879141304254920347402970091128122685670500818936765086024977591545300535871765144273476262642831306695031722779996369303611098660207463 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanP6) / (13 : Rat)) = N3.frac (60153879141304254920347402970091128122685670500818936765086024977591545300535871765144273476262642831306695031722779996369303611098660207463) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((54687312534380041846095558460792523603703639891007613002370501708340078820806219647526236200682827390436639722454573330719914754779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (60153879141304254920347402970091128122685670500818936765086024977591545300535871765144273476262642831306695031722779996369303611098660207463 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanH0) - ((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanP6) / (13 : Rat))) = N3.frac (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((54687312534380041846095558460792523603703639891007613002370501708340078820806219647526236200682827390436639722454573330719914754779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (60153879141304254920347402970091128122685670500818936765086024977591545300535871765144273476262642831306695031722779996369303611098660207463 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (214866938416500179670307111121937175077602802615476545351512253013891536392466530716025531151543513459290648693959760261984329877163004207936284478534522343 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanH0) + ((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanP6) / (13 : Rat))) = N3.frac (214866938416500179670307111121937175077602802615476545351512253013891536392466530716025531151543513459290648693959760261984329877163004207936284478534522343) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((113052727567 : Int) * 549755813888 - (56526363783 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G016082P04AtanUp - q11EdgeS002G016082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((214866938416500179670307111121937175077602802615476545351512253013891536392466530716025531151543513459290648693959760261984329877163004207936284478534522343 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanH0) + ((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P04AtanUp - q11EdgeS002G016082P04AtanDown)) = N3.frac (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082P04AtanSeries.lo = N3.frac (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6a22be0932c81fa
  have hBridge52 : q11EdgeS002G016082P04AtanSeries.hi = N3.frac (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83653963bd756f0e
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanH0) - ((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanP6) / (13 : Rat))) = q11EdgeS002G016082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanH0) + ((q11EdgeS002G016082P04AtanDown * q11EdgeS002G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P04AtanUp - q11EdgeS002G016082P04AtanDown)) = q11EdgeS002G016082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_606b60453d14ae42 : q11EdgeS002G016082P04AtanShifted.lo = N3.frac (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaa2633e58c0931d : q11EdgeS002G016082P04AtanShifted.hi = N3.frac (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanShifted_exact : atanS q11EdgeS002G016082P04AtanReduced = q11EdgeS002G016082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082P04AtanReduced q11EdgeS002G016082P04AtanRatio q11EdgeS002G016082P04AtanIndex q11EdgeS002G016082P04AtanSeries q11EdgeS002G016082P04AtanShifted
    q11EdgeS002G016082P04AtanIndex_exact q11EdgeS002G016082P04AtanRatio_exact q11EdgeS002G016082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P04AtanSeries.lo = N3.frac (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6a22be0932c81fa
  have hBridge5 : q11EdgeS002G016082P04AtanSeries.hi = N3.frac (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83653963bd756f0e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082P04AtanSeries.lo) = N3.frac (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082P04AtanSeries.hi) = N3.frac (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082P04AtanShifted.lo = N3.frac (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_606b60453d14ae42
  have hBridge17 : q11EdgeS002G016082P04AtanShifted.hi = N3.frac (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaa2633e58c0931d
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082P04AtanSeries.lo) = q11EdgeS002G016082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082P04AtanSeries.hi) = q11EdgeS002G016082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0ac80e0b76f439b5 : q11EdgeS002G016082P04AtanPositive.lo = N3.frac (58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65c642752119c431 : q11EdgeS002G016082P04AtanPositive.hi = N3.frac (58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P04AtanPositive_exact : atanP q11EdgeS002G016082P04AtanMagnitude = q11EdgeS002G016082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082P04AtanMagnitude q11EdgeS002G016082P04AtanReduced q11EdgeS002G016082P04AtanShifted q11EdgeS002G016082P04AtanPositive
    q11EdgeS002G016082P04AtanReduced_exact q11EdgeS002G016082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P04AtanMagnitude = N3.frac (129019570070430284491) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (129019570070430284491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115753667339180284490 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082P04AtanShifted.lo = N3.frac (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_606b60453d14ae42
  have hBridge24 : q11EdgeS002G016082P04AtanShifted.hi = N3.frac (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaa2633e58c0931d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (214866938418407449139830004324825956099955683152619090969680976232891790369874365866512948989519847937541720143624669171928499817054571238975693397962986983 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P04AtanShifted.hi) = N3.frac (58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (214866938416453861183368306845648507577315832446822077385226622432582420153233785226144118530284352368713926458979654106809903336565799844155738510174775833 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P04AtanShifted.lo) = N3.frac (58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082P04AtanPositive.lo = N3.frac (58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ac80e0b76f439b5
  have hBridge46 : q11EdgeS002G016082P04AtanPositive.hi = N3.frac (58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65c642752119c431
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P04AtanShifted.hi) = q11EdgeS002G016082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P04AtanShifted.lo) = q11EdgeS002G016082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082P04AtanValue_exact : atanI q11EdgeS002G016082P04AtanArgument = q11EdgeS002G016082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082P04AtanArgument q11EdgeS002G016082P04AtanMagnitude q11EdgeS002G016082P04AtanPositive q11EdgeS002G016082P04AtanValue
    q11EdgeS002G016082P04AtanMagnitude_exact q11EdgeS002G016082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P04AtanArgument = N3.frac (129019570070430284491) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (129019570070430284491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129019570070430284491 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P04AtanPositive.lo = N3.frac (58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ac80e0b76f439b5
  have hBridge10 : q11EdgeS002G016082P04AtanPositive.hi = N3.frac (58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65c642752119c431
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1614451993019 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9406272093703302071510071908594052688968793693994287641272915560897154163093285418989433824646800923313595422945431190698354379115099211274911083771571749133473697234944 rfl
  have hInt13 : (58730983663482176522375593831262114673127222810235117118346389329793556730540696933620027059237537762249990793831358884806605227650464250713584873519389355249745469108469 : Int) * 1099511627776 < ((1614451993019 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30592067731785443190736057077299828553326844588343454720455290731390808852056607518488024212685109004763035080126927587136441443668485730697523683281228250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G016082P04AtanPositive.lo) = N3.frac (1614451993019) 1099511627776 := root129_rdn_cert (1614451993019 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1614451993021 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10377641388803373377087078554512499716484529273887266623999031828014914383682447084572074480488173218311303563341776321855352482871186117257625747771143023354471207927807 rfl
  have hInt17 : (58730983663519438255753947375008879240705845627134896994842412538453577851571761149292603319534911516809124026794603347035462586718117369119435848631464993849683326537483 : Int) * 1099511627776 ≤ (1614451993021 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29620698436685371885159050431381381525811109008450475737729174464273048631467445852905383556843736709765326939730582455979443339912398824714809019281656976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G016082P04AtanPositive.hi) = N3.frac (1614451993021) 1099511627776 := root129_rup_cert (1614451993021 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082P04AtanValue.lo = N3.frac (1614451993019) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G016082P04AtanValue.hi = N3.frac (1614451993021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1614451993019 : Int) * 1099511627776 = (1614451993019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082P04AtanPositive.lo) = q11EdgeS002G016082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1614451993021 : Int) * 1099511627776 = (1614451993021 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082P04AtanPositive.hi) = q11EdgeS002G016082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082P04 : EV := ⟨⟨((-627708521313 : Rat) / 1099511627776), ((-627708519797 : Rat) / 1099511627776)⟩, ⟨((551327171695 : Rat) / 1099511627776), ((551327172617 : Rat) / 1099511627776)⟩, ⟨((1614451993019 : Rat) / 1099511627776), ((1614451993021 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G016082P04AtU_exact : edge q11EdgeS002G016082P04U q11EdgeS002G016082Y = q11EdgeS002G016082P04 := by
  refine q11Edge082_exact q11EdgeS002G016082P04U q11EdgeS002G016082Y q11EdgeS002G016082P04LogArgument q11EdgeS002G016082P04AtanArgument q11EdgeS002G016082P04LogValue q11EdgeS002G016082P04AtanValue q11EdgeS002G016082P04
    q11EdgeS002G016082P04LogArgument_exact q11EdgeS002G016082P04AtanArgument_exact q11EdgeS002G016082P04LogValue_exact q11EdgeS002G016082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P04U = N3.frac (129019570070430284491) (78554548910875045000) := rfl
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
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (129019570070430284491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129019570070430284491 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082P04LogValue.lo = N3.frac (551327171695) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G016082P04LogValue.hi = N3.frac (551327172617) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (551327171695 : Int) * (1099511627776 : Int) = (551327171695 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.lo) = N3.frac (551327171695) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (551327172617 : Int) * (1099511627776 : Int) = (551327172617 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.hi) = N3.frac (551327172617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082P04AtanValue.lo = N3.frac (1614451993019) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G016082P04AtanValue.hi = N3.frac (1614451993021) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((551327171695 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548184456081 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.lo) - (1 : Rat)) = N3.frac (-548184456081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129019570070430284491 : Int) * (-548184456081 : Int) * (86371639942205628676487249920000 : Int) = (-70726522842863292365328924939771 : Int) * 78554548910875045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.lo) - (1 : Rat))) = N3.frac (-70726522842863292365328924939771) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (1614451993019 : Int) * (1079645499277570358456090624 : Int) = (267714538795784475414296875 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082P04AtanValue.lo) = N3.frac (267714538795784475414296875) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-70726522842863292365328924939771 : Int) * 1079645499277570358456090624 + (267714538795784475414296875 : Int) * 86371639942205628676487249920000) * (86371639942205628676487249920000 : Int) = (-49309359739200534332185174939771 : Int) * 86371639942205628676487249920000 * 1079645499277570358456090624 := rfl
  have hBridge57 : ((q11EdgeS002G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P04AtanValue.lo)) = N3.frac (-49309359739200534332185174939771) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((551327172617 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548184455159 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.hi) - (1 : Rat)) = N3.frac (-548184455159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129019570070430284491 : Int) * (-548184455159 : Int) * (86371639942205628676487249920000 : Int) = (-70726522723907248760392202639069 : Int) * 78554548910875045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.hi) - (1 : Rat))) = N3.frac (-70726522723907248760392202639069) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (1614451993021 : Int) * (1079645499277570358456090624 : Int) = (267714538796116122982578125 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082P04AtanValue.hi) = N3.frac (267714538796116122982578125) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-70726522723907248760392202639069 : Int) * 1079645499277570358456090624 + (267714538796116122982578125 : Int) * 86371639942205628676487249920000) * (86371639942205628676487249920000 : Int) = (-49309359620217958921785952639069 : Int) * 86371639942205628676487249920000 * 1079645499277570358456090624 := rfl
  have hBridge77 : ((q11EdgeS002G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P04AtanValue.hi)) = N3.frac (-49309359620217958921785952639069) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86371639942205628676487249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-627708521313 : Int) * 86371639942205628676487249920000 ≤ (-49309359739200534332185174939771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60005615833466093298142574280704 rfl
  have hInt80 : (-49309359739200534332185174939771 : Int) * 1099511627776 < ((-627708521313 : Int)+1) * 86371639942205628676487249920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26366024108739535378344675639295 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P04AtanValue.lo))) = N3.frac (-627708521313) 1099511627776 := root129_rdn_cert (-627708521313 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86371639942205628676487249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-627708519797 : Int)-1) * 86371639942205628676487249920000 < (-49309359620217958921785952639069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29696269860658798269294712979455 rfl
  have hInt84 : (-49309359620217958921785952639069 : Int) * 1099511627776 ≤ (-627708519797 : Int) * 86371639942205628676487249920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56675370081546830407192536940544 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P04AtanValue.hi))) = N3.frac (-627708519797) 1099511627776 := root129_rup_cert (-627708519797 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082P04.g.lo = N3.frac (-627708521313) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-627708521313 : Int) * 1099511627776 = (-627708521313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P04AtanValue.lo))) = q11EdgeS002G016082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082P04.g.hi = N3.frac (-627708519797) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-627708519797 : Int) * 1099511627776 = (-627708519797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P04AtanValue.hi))) = q11EdgeS002G016082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082P04.l.lo = N3.frac (551327171695) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (551327171695 : Int) * 1099511627776 = (551327171695 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.lo) = q11EdgeS002G016082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082P04.l.hi = N3.frac (551327172617) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (551327172617 : Int) * 1099511627776 = (551327172617 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P04LogValue.hi) = q11EdgeS002G016082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082P04.a.lo = N3.frac (1614451993019) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1614451993019 : Int) * 1099511627776 = (1614451993019 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G016082P04AtanValue.lo = q11EdgeS002G016082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082P04.a.hi = N3.frac (1614451993021) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1614451993021 : Int) * 1099511627776 = (1614451993021 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G016082P04AtanValue.hi = q11EdgeS002G016082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082P04_exact : edge (q11EdgeS002G016082X - pinnedEdge 4) q11EdgeS002G016082Y = q11EdgeS002G016082P04 := by
  rw [q11EdgeS002G016082P04U_exact]
  exact q11EdgeS002G016082P04AtU_exact

end Li2Lean.P0.Q11Data
end
