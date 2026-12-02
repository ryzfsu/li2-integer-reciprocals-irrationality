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
def q11EdgeS002G016082P08U : Rat := ((89742295614992761991 : Rat) / 78554548910875045000)
def q11EdgeS002G016082P08LogArgument : Rat := ((8229663797523735326864878491318774284081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082P08AtanArgument : Rat := ((89742295614992761991 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082P08U_exact : q11EdgeS002G016082X - pinnedEdge 8 = q11EdgeS002G016082P08U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 32 - (40 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (89742295614992761991 : Int) * 78554548910875045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G016082X - pinnedEdge 8) = N3.frac (89742295614992761991) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082P08U = N3.frac (89742295614992761991) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89742295614992761991 : Int) * 78554548910875045000 = (89742295614992761991 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X - pinnedEdge 8) = q11EdgeS002G016082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082P08LogArgument_exact : q11EdgeS002G016082P08U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082P08LogArgument := by
  have hBridge1 : q11EdgeS002G016082P08U = N3.frac (89742295614992761991) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89742295614992761991 : Int) * (89742295614992761991 : Int) * (6170817154591059718602667603752025000000 : Int) = (8053679622248749117138315991318774284081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082P08U * q11EdgeS002G016082P08U) = N3.frac (8053679622248749117138315991318774284081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08U ^ 2) = (q11EdgeS002G016082P08U * q11EdgeS002G016082P08U) := pow_two q11EdgeS002G016082P08U
  have hBridge8 : (q11EdgeS002G016082P08U ^ 2) = N3.frac (8053679622248749117138315991318774284081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8053679622248749117138315991318774284081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (8229663797523735326864878491318774284081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082P08U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (8229663797523735326864878491318774284081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082P08LogArgument = N3.frac (8229663797523735326864878491318774284081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8229663797523735326864878491318774284081 : Int) * 6170817154591059718602667603752025000000 = (8229663797523735326864878491318774284081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082P08U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082P08AtanArgument_exact : q11EdgeS002G016082P08U / q11EdgeS002G016082Y = q11EdgeS002G016082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G016082P08U = N3.frac (89742295614992761991) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89742295614992761991 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (89742295614992761991 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082P08U / q11EdgeS002G016082Y) = N3.frac (89742295614992761991) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082P08AtanArgument = N3.frac (89742295614992761991) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89742295614992761991 : Int) * 13265902731250000000 = (89742295614992761991 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082P08U / q11EdgeS002G016082Y) = q11EdgeS002G016082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082P08LogK : Int := 1
def q11EdgeS002G016082P08LogDown : Rat := ((733177698461 : Rat) / 1099511627776)
def q11EdgeS002G016082P08LogUp : Rat := ((366588849231 : Rat) / 549755813888)
def q11EdgeS002G016082P08LogY : Rat := ((-366333929315 : Rat) / 1832689326237)
theorem q11EdgeS002G016082P08LogK_exact : logRed q11EdgeS002G016082P08LogArgument = q11EdgeS002G016082P08LogK := by
  have hBridge1 : q11EdgeS002G016082P08LogArgument = N3.frac (8229663797523735326864878491318774284081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2312133974574698126572813219134419010321 : Int) * 8229663797523735326864878491318774284081 + (-3083560051917151611458798390761124312693 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082P08LogArgument.num = (8229663797523735326864878491318774284081 : Int) ∧ q11EdgeS002G016082P08LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (2312133974574698126572813219134419010321) (-3083560051917151611458798390761124312693) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8229663797523735326864878491318774284081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8229663797523735326864878491318774284081 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8229663797523735326864878491318774284081 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6170817154591059718602667603752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6170817154591059718602667603752025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6170817154591059718602667603752025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8229663797523735326864878491318774284081 : Int) * 1 * (6170817154591059718602667603752025000000 : Int) = (8229663797523735326864878491318774284081 : Int) * 6170817154591059718602667603752025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082P08LogArgument / pow2z (0 : Int)) = N3.frac (8229663797523735326864878491318774284081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt41 : (4 : Int) * 6170817154591059718602667603752025000000 < (8229663797523735326864878491318774284081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5722774206967106183965058948222852242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G016082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G016082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8229663797523735326864878491318774284081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G016082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G016082P08LogDown_exact : rdn (q11EdgeS002G016082P08LogArgument / pow2z q11EdgeS002G016082P08LogK) = q11EdgeS002G016082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P08LogArgument = N3.frac (8229663797523735326864878491318774284081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12341634309182119437205335207504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8229663797523735326864878491318774284081 : Int) * 1 * (12341634309182119437205335207504050000000 : Int) = (8229663797523735326864878491318774284081 : Int) * 6170817154591059718602667603752025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P08LogArgument / pow2z q11EdgeS002G016082P08LogK) = N3.frac (8229663797523735326864878491318774284081) (12341634309182119437205335207504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12341634309182119437205335207504050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733177698461 : Int) * 12341634309182119437205335207504050000000 ≤ (8229663797523735326864878491318774284081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11079898972777691486525362662762304233856 rfl
  have hInt18 : (8229663797523735326864878491318774284081 : Int) * 1099511627776 < ((733177698461 : Int)+1) * 12341634309182119437205335207504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261735336404427950679972544741745766143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082P08LogArgument / pow2z q11EdgeS002G016082P08LogK)) = N3.frac (733177698461) 1099511627776 := root129_rdn_cert (733177698461 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P08LogDown = N3.frac (733177698461) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733177698461 : Int) * 1099511627776 = (733177698461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082P08LogArgument / pow2z q11EdgeS002G016082P08LogK)) = q11EdgeS002G016082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P08LogUp_exact : rup (q11EdgeS002G016082P08LogArgument / pow2z q11EdgeS002G016082P08LogK) = q11EdgeS002G016082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P08LogArgument = N3.frac (8229663797523735326864878491318774284081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12341634309182119437205335207504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8229663797523735326864878491318774284081 : Int) * 1 * (12341634309182119437205335207504050000000 : Int) = (8229663797523735326864878491318774284081 : Int) * 6170817154591059718602667603752025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P08LogArgument / pow2z q11EdgeS002G016082P08LogK) = N3.frac (8229663797523735326864878491318774284081) (12341634309182119437205335207504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12341634309182119437205335207504050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733177698462 : Int)-1) * 12341634309182119437205335207504050000000 < (8229663797523735326864878491318774284081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11079898972777691486525362662762304233855 rfl
  have hInt18 : (8229663797523735326864878491318774284081 : Int) * 1099511627776 ≤ (733177698462 : Int) * 12341634309182119437205335207504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1261735336404427950679972544741745766144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082P08LogArgument / pow2z q11EdgeS002G016082P08LogK)) = N3.frac (733177698462) 1099511627776 := root129_rup_cert (733177698462 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P08LogUp = N3.frac (366588849231) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733177698462 : Int) * 549755813888 = (366588849231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082P08LogArgument / pow2z q11EdgeS002G016082P08LogK)) = q11EdgeS002G016082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P08LogY_exact : logCoordinate q11EdgeS002G016082P08LogDown = q11EdgeS002G016082P08LogY := by
  have hBridge1 : q11EdgeS002G016082P08LogDown = N3.frac (733177698461) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733177698461 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366333929315 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082P08LogDown - (1 : Rat)) = N3.frac (-366333929315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733177698461 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832689326237 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082P08LogDown + (1 : Rat)) = N3.frac (1832689326237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366333929315 : Int) * 1099511627776 * (1832689326237 : Int) = (-366333929315 : Int) * 1099511627776 * (1832689326237 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082P08LogDown - (1 : Rat)) / (q11EdgeS002G016082P08LogDown + (1 : Rat))) = N3.frac (-366333929315) (1832689326237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082P08LogDown = ((q11EdgeS002G016082P08LogDown - (1 : Rat)) / (q11EdgeS002G016082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082P08LogDown = N3.frac (-366333929315) (1832689326237) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt23 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366333929315 : Int) * 1832689326237 = (-366333929315 : Int) * 1832689326237 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082P08LogDown = q11EdgeS002G016082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082P08LogH0 : Rat := ((529572595467225313030396676650766232405145088089969875124817011286422586233268528514364863771284106590748667315156511041796 : Rat) / 522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371)
def q11EdgeS002G016082P08LogH1 : Rat := ((53128523973023637729475477916156615882704064303132151636296953743554980538364641606794945054371473 : Rat) / 155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659)
def q11EdgeS002G016082P08LogH2 : Rat := ((47675019357141795331082627098375760700110027608672864518768584960194546336 : Rat) / 231554530674560180113711235666456828741088996218620639707352331514843686055)
def q11EdgeS002G016082P08LogH3 : Rat := ((2032947323872937165695532613512738223038062806617 : Rat) / 13788136610091708507055058498890546591749338306019)
def q11EdgeS002G016082P08LogH4 : Rat := ((471037737795550937403764 : Rat) / 4105139092392591020264651)
def q11EdgeS002G016082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P08LogP1 : Rat := ((134200547767367416369225 : Rat) / 3358750166503029016580169)
def q11EdgeS002G016082P08LogP2 : Rat := ((18009787021061463642306249637329524481527100625 : Rat) / 11281202680984125142135956953637719938704004068561)
def q11EdgeS002G016082P08LogP3 : Rat := ((2416923283400072677130047588074087782849847663440226492270078728265625 : Rat) / 37890741383109847654970929472692935612178199381228831952112199702428966809)
def q11EdgeS002G016082P08LogP4 : Rat := ((324352428543993948655944740230452004815253754489662076177035114428063150731053636318875390625 : Rat) / 127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721)
def q11EdgeS002G016082P08LogP5 : Rat := ((43528273580279886559206003069604719145378083955005828913056234805065741355043775866340900534806111274733641103515625 : Rat) / 427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849)
def q11EdgeS002G016082P08LogP6 : Rat := ((5841518157841388025655565416014515085124589343943016682356668398837339606283145879853026945496789034769024585258087195336577308320556640625 : Rat) / 1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481)
theorem q11EdgeS002G016082P08LogH6_exact : hsum (q11EdgeS002G016082P08LogY ^ 2) 6 0 = q11EdgeS002G016082P08LogH6 := by
  have hBridge1 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt2 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge6 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge8 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082P08LogH5_exact : hsum (q11EdgeS002G016082P08LogY ^ 2) 5 1 = q11EdgeS002G016082P08LogH5 := by
  have hBridge1 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt2 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge6 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge8 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134200547767367416369225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3358750166503029016580169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH6)) = q11EdgeS002G016082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 5 0 q11EdgeS002G016082P08LogH6 q11EdgeS002G016082P08LogH5 q11EdgeS002G016082P08LogH6_exact hBridge32
theorem q11EdgeS002G016082P08LogH4_exact : hsum (q11EdgeS002G016082P08LogY ^ 2) 4 2 = q11EdgeS002G016082P08LogH4 := by
  have hBridge1 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt2 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge6 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge8 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P08LogH4 = N3.frac (471037737795550937403764) (4105139092392591020264651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36946251831533319182381859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134200547767367416369225 : Int) * (1 : Int) * (36946251831533319182381859 : Int) = (134200547767367416369225 : Int) * 3358750166503029016580169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH5) = N3.frac (134200547767367416369225) (36946251831533319182381859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36946251831533319182381859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4105139092392591020264651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36946251831533319182381859 + (134200547767367416369225 : Int) * 9) * (4105139092392591020264651 : Int) = (471037737795550937403764 : Int) * 9 * 36946251831533319182381859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH5)) = N3.frac (471037737795550937403764) (4105139092392591020264651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4105139092392591020264651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4105139092392591020264651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (471037737795550937403764 : Int) * 4105139092392591020264651 = (471037737795550937403764 : Int) * 4105139092392591020264651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH5)) = q11EdgeS002G016082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 4 1 q11EdgeS002G016082P08LogH5 q11EdgeS002G016082P08LogH4 q11EdgeS002G016082P08LogH5_exact hBridge32
theorem q11EdgeS002G016082P08LogH3_exact : hsum (q11EdgeS002G016082P08LogY ^ 2) 3 3 = q11EdgeS002G016082P08LogH3 := by
  have hBridge1 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt2 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge6 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge8 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P08LogH3 = N3.frac (2032947323872937165695532613512738223038062806617) (13788136610091708507055058498890546591749338306019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P08LogH4 = N3.frac (471037737795550937403764) (4105139092392591020264651) := rfl
  have hInt19 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4105139092392591020264651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13788136610091708507055058498890546591749338306019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134200547767367416369225 : Int) * (471037737795550937403764 : Int) * (13788136610091708507055058498890546591749338306019 : Int) = (63213522431264521830524256528374424216728762900 : Int) * 3358750166503029016580169 * 4105139092392591020264651 := rfl
  have hBridge23 : ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH4) = N3.frac (63213522431264521830524256528374424216728762900) (13788136610091708507055058498890546591749338306019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13788136610091708507055058498890546591749338306019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13788136610091708507055058498890546591749338306019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13788136610091708507055058498890546591749338306019 + (63213522431264521830524256528374424216728762900 : Int) * 7) * (13788136610091708507055058498890546591749338306019 : Int) = (2032947323872937165695532613512738223038062806617 : Int) * 7 * 13788136610091708507055058498890546591749338306019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH4)) = N3.frac (2032947323872937165695532613512738223038062806617) (13788136610091708507055058498890546591749338306019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13788136610091708507055058498890546591749338306019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13788136610091708507055058498890546591749338306019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2032947323872937165695532613512738223038062806617 : Int) * 13788136610091708507055058498890546591749338306019 = (2032947323872937165695532613512738223038062806617 : Int) * 13788136610091708507055058498890546591749338306019 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH4)) = q11EdgeS002G016082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 3 2 q11EdgeS002G016082P08LogH4 q11EdgeS002G016082P08LogH3 q11EdgeS002G016082P08LogH4_exact hBridge32
theorem q11EdgeS002G016082P08LogH2_exact : hsum (q11EdgeS002G016082P08LogY ^ 2) 2 4 = q11EdgeS002G016082P08LogH2 := by
  have hBridge1 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt2 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge6 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge8 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P08LogH2 = N3.frac (47675019357141795331082627098375760700110027608672864518768584960194546336) (231554530674560180113711235666456828741088996218620639707352331514843686055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P08LogH3 = N3.frac (2032947323872937165695532613512738223038062806617) (13788136610091708507055058498890546591749338306019) := rfl
  have hInt19 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13788136610091708507055058498890546591749338306019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46310906134912036022742247133291365748217799243724127941470466302968737211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134200547767367416369225 : Int) * (2032947323872937165695532613512738223038062806617 : Int) * (46310906134912036022742247133291365748217799243724127941470466302968737211 : Int) = (272822644445951861668075993016878990378445672989747315459623731445161825 : Int) * 3358750166503029016580169 * 13788136610091708507055058498890546591749338306019 := rfl
  have hBridge23 : ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH3) = N3.frac (272822644445951861668075993016878990378445672989747315459623731445161825) (46310906134912036022742247133291365748217799243724127941470466302968737211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46310906134912036022742247133291365748217799243724127941470466302968737211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231554530674560180113711235666456828741088996218620639707352331514843686055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46310906134912036022742247133291365748217799243724127941470466302968737211 + (272822644445951861668075993016878990378445672989747315459623731445161825 : Int) * 5) * (231554530674560180113711235666456828741088996218620639707352331514843686055 : Int) = (47675019357141795331082627098375760700110027608672864518768584960194546336 : Int) * 5 * 46310906134912036022742247133291365748217799243724127941470466302968737211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH3)) = N3.frac (47675019357141795331082627098375760700110027608672864518768584960194546336) (231554530674560180113711235666456828741088996218620639707352331514843686055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231554530674560180113711235666456828741088996218620639707352331514843686055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231554530674560180113711235666456828741088996218620639707352331514843686055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47675019357141795331082627098375760700110027608672864518768584960194546336 : Int) * 231554530674560180113711235666456828741088996218620639707352331514843686055 = (47675019357141795331082627098375760700110027608672864518768584960194546336 : Int) * 231554530674560180113711235666456828741088996218620639707352331514843686055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH3)) = q11EdgeS002G016082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 2 3 q11EdgeS002G016082P08LogH3 q11EdgeS002G016082P08LogH2 q11EdgeS002G016082P08LogH3_exact hBridge32
theorem q11EdgeS002G016082P08LogH1_exact : hsum (q11EdgeS002G016082P08LogY ^ 2) 1 5 = q11EdgeS002G016082P08LogH1 := by
  have hBridge1 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt2 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge6 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge8 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P08LogH1 = N3.frac (53128523973023637729475477916156615882704064303132151636296953743554980538364641606794945054371473) (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P08LogH2 = N3.frac (47675019357141795331082627098375760700110027608672864518768584960194546336) (231554530674560180113711235666456828741088996218620639707352331514843686055) := rfl
  have hInt19 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (231554530674560180113711235666456828741088996218620639707352331514843686055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134200547767367416369225 : Int) * (47675019357141795331082627098375760700110027608672864518768584960194546336 : Int) * (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 : Int) = (1279602742509654743887204861950693863517407388228914681745943209394370457906265690615283829381920 : Int) * 3358750166503029016580169 * 231554530674560180113711235666456828741088996218620639707352331514843686055 := rfl
  have hBridge23 : ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH2) = N3.frac (1279602742509654743887204861950693863517407388228914681745943209394370457906265690615283829381920) (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 + (1279602742509654743887204861950693863517407388228914681745943209394370457906265690615283829381920 : Int) * 3) * (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 : Int) = (53128523973023637729475477916156615882704064303132151636296953743554980538364641606794945054371473 : Int) * 3 * 155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH2)) = N3.frac (53128523973023637729475477916156615882704064303132151636296953743554980538364641606794945054371473) (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53128523973023637729475477916156615882704064303132151636296953743554980538364641606794945054371473 : Int) * 155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 = (53128523973023637729475477916156615882704064303132151636296953743554980538364641606794945054371473 : Int) * 155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH2)) = q11EdgeS002G016082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 1 4 q11EdgeS002G016082P08LogH2 q11EdgeS002G016082P08LogH1 q11EdgeS002G016082P08LogH2_exact hBridge32
theorem q11EdgeS002G016082P08LogH0_exact : hsum (q11EdgeS002G016082P08LogY ^ 2) 0 6 = q11EdgeS002G016082P08LogH0 := by
  have hBridge1 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt2 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge6 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge8 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P08LogH0 = N3.frac (529572595467225313030396676650766232405145088089969875124817011286422586233268528514364863771284106590748667315156511041796) (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P08LogH1 = N3.frac (53128523973023637729475477916156615882704064303132151636296953743554980538364641606794945054371473) (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659) := rfl
  have hInt19 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134200547767367416369225 : Int) * (53128523973023637729475477916156615882704064303132151636296953743554980538364641606794945054371473 : Int) * (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 : Int) = (7129877019251483603915029014761995153679523583411611979161764296808110003597944204710092127981606243299611327824075118425 : Int) * 3358750166503029016580169 * 155546763691541948956764819162617766057559970744709710863653031602481830241375127748538983674968659 := rfl
  have hBridge23 : ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH1) = N3.frac (7129877019251483603915029014761995153679523583411611979161764296808110003597944204710092127981606243299611327824075118425) (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 + (7129877019251483603915029014761995153679523583411611979161764296808110003597944204710092127981606243299611327824075118425 : Int) * 1) * (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 : Int) = (529572595467225313030396676650766232405145088089969875124817011286422586233268528514364863771284106590748667315156511041796 : Int) * 1 * 522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH1)) = N3.frac (529572595467225313030396676650766232405145088089969875124817011286422586233268528514364863771284106590748667315156511041796) (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (529572595467225313030396676650766232405145088089969875124817011286422586233268528514364863771284106590748667315156511041796 : Int) * 522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 = (529572595467225313030396676650766232405145088089969875124817011286422586233268528514364863771284106590748667315156511041796 : Int) * 522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P08LogY ^ 2) * q11EdgeS002G016082P08LogH1)) = q11EdgeS002G016082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 0 5 q11EdgeS002G016082P08LogH1 q11EdgeS002G016082P08LogH0 q11EdgeS002G016082P08LogH1_exact hBridge32
theorem q11EdgeS002G016082P08LogP0_exact : (q11EdgeS002G016082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P08LogP0 := by
  have hBridge1 : q11EdgeS002G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082P08LogP1_exact : (q11EdgeS002G016082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P08LogP1 := by
  have hBridge1 : q11EdgeS002G016082P08LogP1 = N3.frac (134200547767367416369225) (3358750166503029016580169) := rfl
  have hBridge2 : q11EdgeS002G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt4 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge8 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge10 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134200547767367416369225 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1 * 3358750166503029016580169 := rfl
  have hBridge15 : (q11EdgeS002G016082P08LogP0 * (q11EdgeS002G016082P08LogY ^ 2)) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134200547767367416369225 : Int) * 3358750166503029016580169 = (134200547767367416369225 : Int) * 3358750166503029016580169 := rfl
  have hBridge19 : (q11EdgeS002G016082P08LogP0 * (q11EdgeS002G016082P08LogY ^ 2)) = q11EdgeS002G016082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 0 q11EdgeS002G016082P08LogP0 q11EdgeS002G016082P08LogP1 q11EdgeS002G016082P08LogP0_exact hBridge19
theorem q11EdgeS002G016082P08LogP2_exact : (q11EdgeS002G016082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P08LogP2 := by
  have hBridge1 : q11EdgeS002G016082P08LogP2 = N3.frac (18009787021061463642306249637329524481527100625) (11281202680984125142135956953637719938704004068561) := rfl
  have hBridge2 : q11EdgeS002G016082P08LogP1 = N3.frac (134200547767367416369225) (3358750166503029016580169) := rfl
  have hBridge3 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt4 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge8 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge10 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge9.trans hBridge8
  have hInt11 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11281202680984125142135956953637719938704004068561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134200547767367416369225 : Int) * (134200547767367416369225 : Int) * (11281202680984125142135956953637719938704004068561 : Int) = (18009787021061463642306249637329524481527100625 : Int) * 3358750166503029016580169 * 3358750166503029016580169 := rfl
  have hBridge15 : (q11EdgeS002G016082P08LogP1 * (q11EdgeS002G016082P08LogY ^ 2)) = N3.frac (18009787021061463642306249637329524481527100625) (11281202680984125142135956953637719938704004068561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11281202680984125142135956953637719938704004068561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11281202680984125142135956953637719938704004068561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18009787021061463642306249637329524481527100625 : Int) * 11281202680984125142135956953637719938704004068561 = (18009787021061463642306249637329524481527100625 : Int) * 11281202680984125142135956953637719938704004068561 := rfl
  have hBridge19 : (q11EdgeS002G016082P08LogP1 * (q11EdgeS002G016082P08LogY ^ 2)) = q11EdgeS002G016082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 1 q11EdgeS002G016082P08LogP1 q11EdgeS002G016082P08LogP2 q11EdgeS002G016082P08LogP1_exact hBridge19
theorem q11EdgeS002G016082P08LogP3_exact : (q11EdgeS002G016082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P08LogP3 := by
  have hBridge1 : q11EdgeS002G016082P08LogP3 = N3.frac (2416923283400072677130047588074087782849847663440226492270078728265625) (37890741383109847654970929472692935612178199381228831952112199702428966809) := rfl
  have hBridge2 : q11EdgeS002G016082P08LogP2 = N3.frac (18009787021061463642306249637329524481527100625) (11281202680984125142135956953637719938704004068561) := rfl
  have hBridge3 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt4 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge8 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge10 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge9.trans hBridge8
  have hInt11 : (11281202680984125142135956953637719938704004068561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37890741383109847654970929472692935612178199381228831952112199702428966809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18009787021061463642306249637329524481527100625 : Int) * (134200547767367416369225 : Int) * (37890741383109847654970929472692935612178199381228831952112199702428966809 : Int) = (2416923283400072677130047588074087782849847663440226492270078728265625 : Int) * 11281202680984125142135956953637719938704004068561 * 3358750166503029016580169 := rfl
  have hBridge15 : (q11EdgeS002G016082P08LogP2 * (q11EdgeS002G016082P08LogY ^ 2)) = N3.frac (2416923283400072677130047588074087782849847663440226492270078728265625) (37890741383109847654970929472692935612178199381228831952112199702428966809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37890741383109847654970929472692935612178199381228831952112199702428966809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37890741383109847654970929472692935612178199381228831952112199702428966809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2416923283400072677130047588074087782849847663440226492270078728265625 : Int) * 37890741383109847654970929472692935612178199381228831952112199702428966809 = (2416923283400072677130047588074087782849847663440226492270078728265625 : Int) * 37890741383109847654970929472692935612178199381228831952112199702428966809 := rfl
  have hBridge19 : (q11EdgeS002G016082P08LogP2 * (q11EdgeS002G016082P08LogY ^ 2)) = q11EdgeS002G016082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 2 q11EdgeS002G016082P08LogP2 q11EdgeS002G016082P08LogP3 q11EdgeS002G016082P08LogP2_exact hBridge19
theorem q11EdgeS002G016082P08LogP4_exact : (q11EdgeS002G016082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P08LogP4 := by
  have hBridge1 : q11EdgeS002G016082P08LogP4 = N3.frac (324352428543993948655944740230452004815253754489662076177035114428063150731053636318875390625) (127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721) := rfl
  have hBridge2 : q11EdgeS002G016082P08LogP3 = N3.frac (2416923283400072677130047588074087782849847663440226492270078728265625) (37890741383109847654970929472692935612178199381228831952112199702428966809) := rfl
  have hBridge3 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt4 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge8 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge10 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge9.trans hBridge8
  have hInt11 : (37890741383109847654970929472692935612178199381228831952112199702428966809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2416923283400072677130047588074087782849847663440226492270078728265625 : Int) * (134200547767367416369225 : Int) * (127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721 : Int) = (324352428543993948655944740230452004815253754489662076177035114428063150731053636318875390625 : Int) * 37890741383109847654970929472692935612178199381228831952112199702428966809 * 3358750166503029016580169 := rfl
  have hBridge15 : (q11EdgeS002G016082P08LogP3 * (q11EdgeS002G016082P08LogY ^ 2)) = N3.frac (324352428543993948655944740230452004815253754489662076177035114428063150731053636318875390625) (127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (324352428543993948655944740230452004815253754489662076177035114428063150731053636318875390625 : Int) * 127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721 = (324352428543993948655944740230452004815253754489662076177035114428063150731053636318875390625 : Int) * 127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721 := rfl
  have hBridge19 : (q11EdgeS002G016082P08LogP3 * (q11EdgeS002G016082P08LogY ^ 2)) = q11EdgeS002G016082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 3 q11EdgeS002G016082P08LogP3 q11EdgeS002G016082P08LogP4 q11EdgeS002G016082P08LogP3_exact hBridge19
theorem q11EdgeS002G016082P08LogP5_exact : (q11EdgeS002G016082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P08LogP5 := by
  have hBridge1 : q11EdgeS002G016082P08LogP5 = N3.frac (43528273580279886559206003069604719145378083955005828913056234805065741355043775866340900534806111274733641103515625) (427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849) := rfl
  have hBridge2 : q11EdgeS002G016082P08LogP4 = N3.frac (324352428543993948655944740230452004815253754489662076177035114428063150731053636318875390625) (127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721) := rfl
  have hBridge3 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt4 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge8 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge10 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge9.trans hBridge8
  have hInt11 : (127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (324352428543993948655944740230452004815253754489662076177035114428063150731053636318875390625 : Int) * (134200547767367416369225 : Int) * (427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849 : Int) = (43528273580279886559206003069604719145378083955005828913056234805065741355043775866340900534806111274733641103515625 : Int) * 127265533929443412782807579314869081319821794245671581615716116765666952015670559066986441188610721 * 3358750166503029016580169 := rfl
  have hBridge15 : (q11EdgeS002G016082P08LogP4 * (q11EdgeS002G016082P08LogY ^ 2)) = N3.frac (43528273580279886559206003069604719145378083955005828913056234805065741355043775866340900534806111274733641103515625) (427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43528273580279886559206003069604719145378083955005828913056234805065741355043775866340900534806111274733641103515625 : Int) * 427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849 = (43528273580279886559206003069604719145378083955005828913056234805065741355043775866340900534806111274733641103515625 : Int) * 427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849 := rfl
  have hBridge19 : (q11EdgeS002G016082P08LogP4 * (q11EdgeS002G016082P08LogY ^ 2)) = q11EdgeS002G016082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 4 q11EdgeS002G016082P08LogP4 q11EdgeS002G016082P08LogP5 q11EdgeS002G016082P08LogP4_exact hBridge19
theorem q11EdgeS002G016082P08LogP6_exact : (q11EdgeS002G016082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P08LogP6 := by
  have hBridge1 : q11EdgeS002G016082P08LogP6 = N3.frac (5841518157841388025655565416014515085124589343943016682356668398837339606283145879853026945496789034769024585258087195336577308320556640625) (1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481) := rfl
  have hBridge2 : q11EdgeS002G016082P08LogP5 = N3.frac (43528273580279886559206003069604719145378083955005828913056234805065741355043775866340900534806111274733641103515625) (427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849) := rfl
  have hBridge3 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hInt4 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge8 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge10 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge9.trans hBridge8
  have hInt11 : (427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43528273580279886559206003069604719145378083955005828913056234805065741355043775866340900534806111274733641103515625 : Int) * (134200547767367416369225 : Int) * (1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481 : Int) = (5841518157841388025655565416014515085124589343943016682356668398837339606283145879853026945496789034769024585258087195336577308320556640625 : Int) * 427453133275614951348939529884003466842108189141729488028263383900593662369730478071535722253611136647912863989635629391849 * 3358750166503029016580169 := rfl
  have hBridge15 : (q11EdgeS002G016082P08LogP5 * (q11EdgeS002G016082P08LogY ^ 2)) = N3.frac (5841518157841388025655565416014515085124589343943016682356668398837339606283145879853026945496789034769024585258087195336577308320556640625) (1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5841518157841388025655565416014515085124589343943016682356668398837339606283145879853026945496789034769024585258087195336577308320556640625 : Int) * 1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481 = (5841518157841388025655565416014515085124589343943016682356668398837339606283145879853026945496789034769024585258087195336577308320556640625 : Int) * 1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481 := rfl
  have hBridge19 : (q11EdgeS002G016082P08LogP5 * (q11EdgeS002G016082P08LogY ^ 2)) = q11EdgeS002G016082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08LogY ^ 2) 5 q11EdgeS002G016082P08LogP5 q11EdgeS002G016082P08LogP6 q11EdgeS002G016082P08LogP5_exact hBridge19
def q11EdgeS002G016082P08LogPositive : QI := ⟨((316564672411 : Rat) / 1099511627776), ((79141169035 : Rat) / 274877906944)⟩
theorem q11EdgeS002G016082P08LogPositive_exact : logPos q11EdgeS002G016082P08LogArgument q11EdgeS002G016082P08LogK = q11EdgeS002G016082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082P08LogArgument q11EdgeS002G016082P08LogK q11EdgeS002G016082P08LogDown q11EdgeS002G016082P08LogUp q11EdgeS002G016082P08LogY q11EdgeS002G016082P08LogH0 q11EdgeS002G016082P08LogP6 q11EdgeS002G016082P08LogPositive
    q11EdgeS002G016082P08LogDown_exact q11EdgeS002G016082P08LogUp_exact q11EdgeS002G016082P08LogY_exact q11EdgeS002G016082P08LogH0_exact q11EdgeS002G016082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P08LogDown = N3.frac (733177698461) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P08LogUp = N3.frac (366588849231) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082P08LogY = N3.frac (-366333929315) (1832689326237) := rfl
  have hBridge7 : q11EdgeS002G016082P08LogH0 = N3.frac (529572595467225313030396676650766232405145088089969875124817011286422586233268528514364863771284106590748667315156511041796) (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371) := rfl
  have hBridge8 : q11EdgeS002G016082P08LogP6 = N3.frac (5841518157841388025655565416014515085124589343943016682356668398837339606283145879853026945496789034769024585258087195336577308320556640625) (1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733177698461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733177698460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832689326237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832689326236 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366333929315 : Int) * 1 < (0 : Int) * 1832689326237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366333929314 rfl
  have hBridge16 : q11EdgeS002G016082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082P08LogY) = N3.frac (366333929315) (1832689326237) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366333929315) (1832689326237))
  have hInt18 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366333929315 : Int) * (529572595467225313030396676650766232405145088089969875124817011286422586233268528514364863771284106590748667315156511041796 : Int) * (957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 : Int) = (-194000409755051607222856084590592707922495283142670472594454091814909888924397685226195399966909196230598247925160996144147312874649740 : Int) * 1832689326237 * 522442718447973829426481647636004237251465564506558263145655246989614476229670584309654771643302500347449055987332435923371 := rfl
  have hBridge22 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0) = N3.frac (-194000409755051607222856084590592707922495283142670472594454091814909888924397685226195399966909196230598247925160996144147312874649740) (957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-194000409755051607222856084590592707922495283142670472594454091814909888924397685226195399966909196230598247925160996144147312874649740 : Int) * (957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 : Int) = (-388000819510103214445712169181185415844990566285340945188908183629819777848795370452390799933818392461196495850321992288294625749299480 : Int) * 1 * 957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) = N3.frac (-388000819510103214445712169181185415844990566285340945188908183629819777848795370452390799933818392461196495850321992288294625749299480) (957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2631207245040906527477836201262276533771788532761812090135429550247756437449494093856982775641793487047820319849844203737708245801033615990214655684904861073997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366333929315 : Int) * (5841518157841388025655565416014515085124589343943016682356668398837339606283145879853026945496789034769024585258087195336577308320556640625 : Int) * (2631207245040906527477836201262276533771788532761812090135429550247756437449494093856982775641793487047820319849844203737708245801033615990214655684904861073997 : Int) = (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875 : Int) * 1832689326237 * 1435708282561713170861077072573183780070722132249190032545849788255049856515095607569935242067164653021994136437520558463718511036459394359223642481 := rfl
  have hBridge32 : ((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) = N3.frac (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875) (2631207245040906527477836201262276533771788532761812090135429550247756437449494093856982775641793487047820319849844203737708245801033615990214655684904861073997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1832689326237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366333929315 : Int) * (-366333929315 : Int) * (3358750166503029016580169 : Int) = (134200547767367416369225 : Int) * 1832689326237 * 1832689326237 := rfl
  have hBridge37 : (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) = N3.frac (134200547767367416369225) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082P08LogY ^ 2) = (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogY) := pow_two q11EdgeS002G016082P08LogY
  have hBridge39 : (q11EdgeS002G016082P08LogY ^ 2) = N3.frac (134200547767367416369225) (3358750166503029016580169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3358750166503029016580169 - (134200547767367416369225 : Int) * 1) * (3358750166503029016580169 : Int) = (3224549618735661600210944 : Int) * 1 * 3358750166503029016580169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2)) = N3.frac (3224549618735661600210944) (3358750166503029016580169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2631207245040906527477836201262276533771788532761812090135429550247756437449494093856982775641793487047820319849844203737708245801033615990214655684904861073997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3358750166503029016580169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2526076039661139870528945675810898060498816787962132135960937731511819112237863356377772603113568963529832862517308856424279844274369195253222348851654606979072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3224549618735661600210944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875 : Int) * 3358750166503029016580169 * (2526076039661139870528945675810898060498816787962132135960937731511819112237863356377772603113568963529832862517308856424279844274369195253222348851654606979072 : Int) = (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875 : Int) * 2631207245040906527477836201262276533771788532761812090135429550247756437449494093856982775641793487047820319849844203737708245801033615990214655684904861073997 * (3224549618735661600210944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))) = N3.frac (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875) (2526076039661139870528945675810898060498816787962132135960937731511819112237863356377772603113568963529832862517308856424279844274369195253222348851654606979072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2526076039661139870528945675810898060498816787962132135960937731511819112237863356377772603113568963529832862517308856424279844274369195253222348851654606979072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1263038019830569935264472837905449030249408393981066067980468865755909556118931678188886301556784481764916431258654428212139922137184597626611174425827303489536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875 : Int) * (1263038019830569935264472837905449030249408393981066067980468865755909556118931678188886301556784481764916431258654428212139922137184597626611174425827303489536 : Int) = (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875 : Int) * 1 * 2526076039661139870528945675810898060498816787962132135960937731511819112237863356377772603113568963529832862517308856424279844274369195253222348851654606979072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2)))) = N3.frac (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875) (1263038019830569935264472837905449030249408393981066067980468865755909556118931678188886301556784481764916431258654428212139922137184597626611174425827303489536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G016082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G016082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G016082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((366588849231 : Int) * 1099511627776 - (733177698461 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G016082P08LogUp - q11EdgeS002G016082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733177698461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733177698461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733177698461 : Int) = (1 : Int) * 1099511627776 * (733177698461 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082P08LogUp - q11EdgeS002G016082P08LogDown) / q11EdgeS002G016082P08LogDown) = N3.frac (1) (733177698461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1263038019830569935264472837905449030249408393981066067980468865755909556118931678188886301556784481764916431258654428212139922137184597626611174425827303489536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-388000819510103214445712169181185415844990566285340945188908183629819777848795370452390799933818392461196495850321992288294625749299480 : Int) * 1263038019830569935264472837905449030249408393981066067980468865755909556118931678188886301556784481764916431258654428212139922137184597626611174425827303489536 - (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875 : Int) * 957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927) * (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 : Int) = (-5630075549331333368901057112599636238581449343367118832278329458187748294883207361776233689726529900640943731613916997427144997546905747272155156645025714431665 : Int) * 957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 * 1263038019830569935264472837905449030249408393981066067980468865755909556118931678188886301556784481764916431258654428212139922137184597626611174425827303489536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))))) = N3.frac (-5630075549331333368901057112599636238581449343367118832278329458187748294883207361776233689726529900640943731613916997427144997546905747272155156645025714431665) (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5630075549331333368901057112599636238581449343367118832278329458187748294883207361776233689726529900640943731613916997427144997546905747272155156645025714431665 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896) * (6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 : Int) = (1907400186972618535398441273916752727180829147777003576573228647030404521320953455465367506184521541618162631076109993028262057019976153631311725995207578098338752483599182491 : Int) * 13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))))) + ((q11EdgeS002G016082P08LogK : Rat) * L2.lo)) = N3.frac (1907400186972618535398441273916752727180829147777003576573228647030404521320953455465367506184521541618162631076109993028262057019976153631311725995207578098338752483599182491) (6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1263038019830569935264472837905449030249408393981066067980468865755909556118931678188886301556784481764916431258654428212139922137184597626611174425827303489536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-388000819510103214445712169181185415844990566285340945188908183629819777848795370452390799933818392461196495850321992288294625749299480 : Int) * 1263038019830569935264472837905449030249408393981066067980468865755909556118931678188886301556784481764916431258654428212139922137184597626611174425827303489536 + (2139946299926956053971993307646619938208032520692423296702313568838572195510779892625912255640411071822542929767433305648536309300335757748172607421875 : Int) * 957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927) * (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 : Int) = (-5630075502252514770508023925215783470355810702790403377045016930736849780434619060539076051956460276551900151517972542543612273279106942664768486185228351150415 : Int) * 957475193669843847789427414931474249391265522156331124652195862799280376977736635226919307217036152655343868819105972799338772951784927 * 1263038019830569935264472837905449030249408393981066067980468865755909556118931678188886301556784481764916431258654428212139922137184597626611174425827303489536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))))) = N3.frac (-5630075502252514770508023925215783470355810702790403377045016930736849780434619060539076051956460276551900151517972542543612273279106942664768486185228351150415) (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733177698461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5630075502252514770508023925215783470355810702790403377045016930736849780434619060539076051956460276551900151517972542543612273279106942664768486185228351150415 : Int) * 733177698461 + (1 : Int) * 13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896) * (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 : Int) = (-5630075502233565178550576649732063005062873212440418250680127714625462785005353288976536341740469851120884049912934826429226574136357333498804110727120587168079 : Int) * 13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 * 733177698461 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))))) + ((q11EdgeS002G016082P08LogUp - q11EdgeS002G016082P08LogDown) / q11EdgeS002G016082P08LogDown)) = N3.frac (-5630075502233565178550576649732063005062873212440418250680127714625462785005353288976536341740469851120884049912934826429226574136357333498804110727120587168079) (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5630075502233565178550576649732063005062873212440418250680127714625462785005353288976536341740469851120884049912934826429226574136357333498804110727120587168079 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896) * (6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 : Int) = (1907400209430584477001326463490855845508201380282640040182421130882827825223407464675483107296586045278430189659420501898068587092376061927746407440049991923125283416351839589 : Int) * 13893418218136269287909201216959939332743492333791726747785157523315005117308248460077749317124629299414080743845198710333539143509030573892722918684100338384896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))))) + ((q11EdgeS002G016082P08LogUp - q11EdgeS002G016082P08LogDown) / q11EdgeS002G016082P08LogDown)) + ((q11EdgeS002G016082P08LogK : Rat) * L2.hi)) = N3.frac (1907400209430584477001326463490855845508201380282640040182421130882827825223407464675483107296586045278430189659420501898068587092376061927746407440049991923125283416351839589) (6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316564672411 : Int) * 6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 ≤ (1907400186972618535398441273916752727180829147777003576573228647030404521320953455465367506184521541618162631076109993028262057019976153631311725995207578098338752483599182491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4948512166679422958439541928485394460779640111923480097488419147480905984041874834087570023663899819065803394647722857089697460739609857074308547336633816703299883822288470016 rfl
  have hInt115 : (1907400186972618535398441273916752727180829147777003576573228647030404521320953455465367506184521541618162631076109993028262057019976153631311725995207578098338752483599182491 : Int) * 1099511627776 < ((316564672411 : Int)+1) * 6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1676385894184200321088695040966480907693170792480076129139482656162799916774207386027018388203541977911278258873432838984568564569490567641078281412117031296700116177711529983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))))) + ((q11EdgeS002G016082P08LogK : Rat) * L2.lo))) = N3.frac (316564672411) 1099511627776 := root129_rdn_cert (316564672411 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316564676140 : Int)-1) * 6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 < (1907400209430584477001326463490855845508201380282640040182421130882827825223407464675483107296586045278430189659420501898068587092376061927746407440049991923125283416351839589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123230256848690243836583619300602613076075693309283066153037399728448529278858830760728793251174122126577182067151830324673410259250250790916956289517154294349482033428824063 rfl
  have hInt119 : (1907400209430584477001326463490855845508201380282640040182421130882827825223407464675483107296586045278430189659420501898068587092376061927746407440049991923125283416351839589 : Int) * 1099511627776 ≤ (316564676140 : Int) * 6624898060863623279528236969451875368472810904403556226627901803643705900816082220114588411867441796977081653521155696074266025309100424715386828748750848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6501667804014933035691653350151272755396735211094273160474864403915257371537223389353859618616267674850504471454003865749592615049850173924469872459233693705650517966571175936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))))) + ((q11EdgeS002G016082P08LogUp - q11EdgeS002G016082P08LogDown) / q11EdgeS002G016082P08LogDown)) + ((q11EdgeS002G016082P08LogK : Rat) * L2.hi))) = N3.frac (316564676140) 1099511627776 := root129_rup_cert (316564676140 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082P08LogPositive.lo = N3.frac (316564672411) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G016082P08LogPositive.hi = N3.frac (79141169035) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316564672411 : Int) * 1099511627776 = (316564672411 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))))) + ((q11EdgeS002G016082P08LogK : Rat) * L2.lo))) = q11EdgeS002G016082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316564676140 : Int) * 274877906944 = (79141169035 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082P08LogY * q11EdgeS002G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P08LogY) * q11EdgeS002G016082P08LogP6) / ((1 : Rat) - (q11EdgeS002G016082P08LogY ^ 2))))) + ((q11EdgeS002G016082P08LogUp - q11EdgeS002G016082P08LogDown) / q11EdgeS002G016082P08LogDown)) + ((q11EdgeS002G016082P08LogK : Rat) * L2.hi))) = q11EdgeS002G016082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082P08LogValue : QI := ⟨((316564672411 : Rat) / 1099511627776), ((79141169035 : Rat) / 274877906944)⟩
theorem q11EdgeS002G016082P08LogValue_exact : logI q11EdgeS002G016082P08LogArgument = q11EdgeS002G016082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082P08LogArgument q11EdgeS002G016082P08LogK q11EdgeS002G016082P08LogPositive q11EdgeS002G016082P08LogValue q11EdgeS002G016082P08LogK_exact q11EdgeS002G016082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P08LogArgument = N3.frac (8229663797523735326864878491318774284081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (8229663797523735326864878491318774284081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8229663797523735326864878491318774284080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P08LogPositive.lo = N3.frac (316564672411) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G016082P08LogPositive.hi = N3.frac (79141169035) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G016082P08LogValue.lo = N3.frac (316564672411) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G016082P08LogValue.hi = N3.frac (79141169035) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316564672411 : Int) * 1099511627776 = (316564672411 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G016082P08LogPositive.lo = q11EdgeS002G016082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79141169035 : Int) * 274877906944 = (79141169035 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G016082P08LogPositive.hi = q11EdgeS002G016082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082P08AtanMagnitude : Rat := ((89742295614992761991 : Rat) / 13265902731250000000)
def q11EdgeS002G016082P08AtanReduced : Rat := ((13265902731250000000 : Rat) / 89742295614992761991)
def q11EdgeS002G016082P08AtanRatio : Rat := ((-36678684689992761991 : Rat) / 372235085191221047964)
def q11EdgeS002G016082P08AtanDown : Rat := ((-54170928417 : Rat) / 549755813888)
def q11EdgeS002G016082P08AtanUp : Rat := ((-108341856833 : Rat) / 1099511627776)
def q11EdgeS002G016082P08AtanIndex : Nat := 1
theorem q11EdgeS002G016082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082P08AtanArgument = q11EdgeS002G016082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082P08AtanArgument = N3.frac (89742295614992761991) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (89742295614992761991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89742295614992761991 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082P08AtanMagnitude = N3.frac (89742295614992761991) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89742295614992761991 : Int) * 13265902731250000000 = (89742295614992761991 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082P08AtanArgument = q11EdgeS002G016082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082P08AtanMagnitude = q11EdgeS002G016082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G016082P08AtanMagnitude = N3.frac (89742295614992761991) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (89742295614992761991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76476392883742761990 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (89742295614992761991 : Int) = (13265902731250000000 : Int) * 1 * (89742295614992761991 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082P08AtanMagnitude) = N3.frac (13265902731250000000) (89742295614992761991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082P08AtanReduced = N3.frac (13265902731250000000) (89742295614992761991) := rfl
  have hInt14 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 89742295614992761991 = (13265902731250000000 : Int) * 89742295614992761991 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082P08AtanMagnitude) = q11EdgeS002G016082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082P08AtanIndex_exact : atIdx q11EdgeS002G016082P08AtanReduced = q11EdgeS002G016082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G016082P08AtanReduced = N3.frac (13265902731250000000) (89742295614992761991) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (89742295614992761991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89742295614992761990 rfl
  have hInt12 : (1 : Int) * 89742295614992761991 ≤ (13265902731250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16384926235007238009 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G016082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (89742295614992761991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89742295614992761990 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (13265902731250000000 : Int) * 8 < (3 : Int) * 89742295614992761991 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163099664994978285972 rfl
  have hBridge25 : q11EdgeS002G016082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G016082P08AtanIndex]
theorem q11EdgeS002G016082P08AtanRatio_exact : (q11EdgeS002G016082P08AtanReduced - (q11EdgeS002G016082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082P08AtanReduced * ((q11EdgeS002G016082P08AtanIndex : Rat) / 4)) = q11EdgeS002G016082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G016082P08AtanReduced = N3.frac (13265902731250000000) (89742295614992761991) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G016082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G016082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G016082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (358969182459971047964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 4 - (1 : Int) * 89742295614992761991) * (358969182459971047964 : Int) = (-36678684689992761991 : Int) * 89742295614992761991 * 4 := rfl
  have hBridge16 : (q11EdgeS002G016082P08AtanReduced - ((q11EdgeS002G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-36678684689992761991) (358969182459971047964) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (1 : Int) * (89742295614992761991 : Int) = (3316475682812500000 : Int) * 89742295614992761991 * 4 := rfl
  have hBridge22 : (q11EdgeS002G016082P08AtanReduced * ((q11EdgeS002G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3316475682812500000) (89742295614992761991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 89742295614992761991 + (3316475682812500000 : Int) * 1) * (89742295614992761991 : Int) = (93058771297805261991 : Int) * 1 * 89742295614992761991 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082P08AtanReduced * ((q11EdgeS002G016082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (93058771297805261991) (89742295614992761991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (358969182459971047964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89742295614992761991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372235085191221047964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93058771297805261991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-36678684689992761991 : Int) * 89742295614992761991 * (372235085191221047964 : Int) = (-36678684689992761991 : Int) * 358969182459971047964 * (93058771297805261991 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P08AtanReduced - ((q11EdgeS002G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P08AtanReduced * ((q11EdgeS002G016082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-36678684689992761991) (372235085191221047964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082P08AtanRatio = N3.frac (-36678684689992761991) (372235085191221047964) := rfl
  have hInt35 : (372235085191221047964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (372235085191221047964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-36678684689992761991 : Int) * 372235085191221047964 = (-36678684689992761991 : Int) * 372235085191221047964 := rfl
  have hBridge38 : ((q11EdgeS002G016082P08AtanReduced - ((q11EdgeS002G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P08AtanReduced * ((q11EdgeS002G016082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082P08AtanDown_exact : rdn q11EdgeS002G016082P08AtanRatio = q11EdgeS002G016082P08AtanDown := by
  have hBridge1 : q11EdgeS002G016082P08AtanRatio = N3.frac (-36678684689992761991) (372235085191221047964) := rfl
  have hInt2 : 0 < (372235085191221047964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-108341856834 : Int) * 372235085191221047964 ≤ (-36678684689992761991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202472617780582523960 rfl
  have hInt4 : (-36678684689992761991 : Int) * 1099511627776 < ((-108341856834 : Int)+1) * 372235085191221047964 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169762467410638524003 rfl
  have hBridge5 : (rdn q11EdgeS002G016082P08AtanRatio) = N3.frac (-108341856834) 1099511627776 := root129_rdn_cert (-108341856834 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108341856834 : Int) * 549755813888 = (-54170928417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082P08AtanRatio) = q11EdgeS002G016082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082P08AtanUp_exact : rup q11EdgeS002G016082P08AtanRatio = q11EdgeS002G016082P08AtanUp := by
  have hBridge1 : q11EdgeS002G016082P08AtanRatio = N3.frac (-36678684689992761991) (372235085191221047964) := rfl
  have hInt2 : 0 < (372235085191221047964 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-108341856833 : Int)-1) * 372235085191221047964 < (-36678684689992761991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202472617780582523959 rfl
  have hInt4 : (-36678684689992761991 : Int) * 1099511627776 ≤ (-108341856833 : Int) * 372235085191221047964 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169762467410638524004 rfl
  have hBridge5 : (rup q11EdgeS002G016082P08AtanRatio) = N3.frac (-108341856833) 1099511627776 := root129_rup_cert (-108341856833 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P08AtanUp = N3.frac (-108341856833) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108341856833 : Int) * 1099511627776 = (-108341856833 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082P08AtanRatio) = q11EdgeS002G016082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082P08AtanH0 : Rat := ((967741434644425536245102120509121047760937190591725585616690534889294991842912421078057607444516442706393682478637392413 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G016082P08AtanH1 : Rat := ((3193739200744022104259675337768159817183605366226920632076561597991446179304931484705179450196329 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G016082P08AtanH2 : Rat := ((2111105706559162684815206546701324181197523651700275184891890904313812893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G016082P08AtanH3 : Rat := ((997254774592586698048890832580814220896635631495 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G016082P08AtanH4 : Rat := ((3298135598570192587308983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G016082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P08AtanP1 : Rat := ((2934489485559738125889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G016082P08AtanP2 : Rat := ((8611228540860656514863060323903730012040321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G016082P08AtanP3 : Rat := ((25269559610907522318125608672139797531788272515920777681641970369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G016082P08AtanP4 : Rat := ((74153256982933151488592168142459117360502575062139092760611342597229764739629329783041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G016082P08AtanP5 : Rat := ((217601952936426562593378219539791372695878997554439205069893890524570654980755533324419640925181500315248449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G016082P08AtanP6 : Rat := ((638550642929208730731384500374235198436327444170684597994000126708303074718904103421369855606698120041664177806689194532673996161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G016082P08AtanH6_exact : hsum (-q11EdgeS002G016082P08AtanDown ^ 2) 6 0 = q11EdgeS002G016082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge8 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (-2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082P08AtanH5_exact : hsum (-q11EdgeS002G016082P08AtanDown ^ 2) 5 1 = q11EdgeS002G016082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge8 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (-2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2934489485559738125889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH6)) = q11EdgeS002G016082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P08AtanDown ^ 2) 5 0 q11EdgeS002G016082P08AtanH6 q11EdgeS002G016082P08AtanH5 q11EdgeS002G016082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_87111b5ed6c29279 : q11EdgeS002G016082P08AtanH4 = N3.frac (3298135598570192587308983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanH4_exact : hsum (-q11EdgeS002G016082P08AtanDown ^ 2) 4 2 = q11EdgeS002G016082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge8 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (-2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P08AtanH4 = N3.frac (3298135598570192587308983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_87111b5ed6c29279
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2934489485559738125889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2934489485559738125889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH5) = N3.frac (-2934489485559738125889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2934489485559738125889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298135598570192587308983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH5)) = N3.frac (3298135598570192587308983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298135598570192587308983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298135598570192587308983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH5)) = q11EdgeS002G016082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P08AtanDown ^ 2) 4 1 q11EdgeS002G016082P08AtanH5 q11EdgeS002G016082P08AtanH4 q11EdgeS002G016082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c533acc6cfa4b897 : q11EdgeS002G016082P08AtanH3 = N3.frac (997254774592586698048890832580814220896635631495) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanH3_exact : hsum (-q11EdgeS002G016082P08AtanDown ^ 2) 3 3 = q11EdgeS002G016082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge8 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (-2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P08AtanH3 = N3.frac (997254774592586698048890832580814220896635631495) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c533acc6cfa4b897
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P08AtanH4 = N3.frac (3298135598570192587308983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_87111b5ed6c29279
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2934489485559738125889 : Int) * (3298135598570192587308983 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1075371581772722602306069987375765016688284543 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH4) = N3.frac (-1075371581772722602306069987375765016688284543) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1075371581772722602306069987375765016688284543 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997254774592586698048890832580814220896635631495 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH4)) = N3.frac (997254774592586698048890832580814220896635631495) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997254774592586698048890832580814220896635631495 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997254774592586698048890832580814220896635631495 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH4)) = q11EdgeS002G016082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P08AtanDown ^ 2) 3 2 q11EdgeS002G016082P08AtanH4 q11EdgeS002G016082P08AtanH3 q11EdgeS002G016082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e6754be5cfa4e48 : q11EdgeS002G016082P08AtanH2 = N3.frac (2111105706559162684815206546701324181197523651700275184891890904313812893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanH2_exact : hsum (-q11EdgeS002G016082P08AtanDown ^ 2) 2 4 = q11EdgeS002G016082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge8 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (-2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P08AtanH2 = N3.frac (2111105706559162684815206546701324181197523651700275184891890904313812893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e6754be5cfa4e48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P08AtanH3 = N3.frac (997254774592586698048890832580814220896635631495) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c533acc6cfa4b897
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2934489485559738125889 : Int) * (997254774592586698048890832580814220896635631495 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2926433650466192342939651775999931631483582345640774819633311323274055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH3) = N3.frac (-2926433650466192342939651775999931631483582345640774819633311323274055) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2926433650466192342939651775999931631483582345640774819633311323274055 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2111105706559162684815206546701324181197523651700275184891890904313812893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH3)) = N3.frac (2111105706559162684815206546701324181197523651700275184891890904313812893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2111105706559162684815206546701324181197523651700275184891890904313812893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2111105706559162684815206546701324181197523651700275184891890904313812893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH3)) = q11EdgeS002G016082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P08AtanDown ^ 2) 2 3 q11EdgeS002G016082P08AtanH3 q11EdgeS002G016082P08AtanH2 q11EdgeS002G016082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_775e5508d8757b70 : q11EdgeS002G016082P08AtanH1 = N3.frac (3193739200744022104259675337768159817183605366226920632076561597991446179304931484705179450196329) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanH1_exact : hsum (-q11EdgeS002G016082P08AtanDown ^ 2) 1 5 = q11EdgeS002G016082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge8 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (-2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P08AtanH1 = N3.frac (3193739200744022104259675337768159817183605366226920632076561597991446179304931484705179450196329) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_775e5508d8757b70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P08AtanH2 = N3.frac (2111105706559162684815206546701324181197523651700275184891890904313812893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e6754be5cfa4e48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2934489485559738125889 : Int) * (2111105706559162684815206546701324181197523651700275184891890904313812893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6195017498803024780737591675297722556039410616171399242202148340812985056619989159263625286877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH2) = N3.frac (-6195017498803024780737591675297722556039410616171399242202148340812985056619989159263625286877) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6195017498803024780737591675297722556039410616171399242202148340812985056619989159263625286877 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3193739200744022104259675337768159817183605366226920632076561597991446179304931484705179450196329 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH2)) = N3.frac (3193739200744022104259675337768159817183605366226920632076561597991446179304931484705179450196329) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3193739200744022104259675337768159817183605366226920632076561597991446179304931484705179450196329 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3193739200744022104259675337768159817183605366226920632076561597991446179304931484705179450196329 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH2)) = q11EdgeS002G016082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P08AtanDown ^ 2) 1 4 q11EdgeS002G016082P08AtanH2 q11EdgeS002G016082P08AtanH1 q11EdgeS002G016082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_757d613ff88d042d : q11EdgeS002G016082P08AtanH0 = N3.frac (967741434644425536245102120509121047760937190591725585616690534889294991842912421078057607444516442706393682478637392413) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanH0_exact : hsum (-q11EdgeS002G016082P08AtanDown ^ 2) 0 6 = q11EdgeS002G016082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge8 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (-2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P08AtanH0 = N3.frac (967741434644425536245102120509121047760937190591725585616690534889294991842912421078057607444516442706393682478637392413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_757d613ff88d042d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P08AtanH1 = N3.frac (3193739200744022104259675337768159817183605366226920632076561597991446179304931484705179450196329) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_775e5508d8757b70
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2934489485559738125889 : Int) * (3193739200744022104259675337768159817183605366226920632076561597991446179304931484705179450196329 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3123998034734431545453427558417596396227585032543020281555414591319592606778848387189913075847878683081631202522553827 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH1) = N3.frac (-3123998034734431545453427558417596396227585032543020281555414591319592606778848387189913075847878683081631202522553827) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3123998034734431545453427558417596396227585032543020281555414591319592606778848387189913075847878683081631202522553827 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967741434644425536245102120509121047760937190591725585616690534889294991842912421078057607444516442706393682478637392413 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH1)) = N3.frac (967741434644425536245102120509121047760937190591725585616690534889294991842912421078057607444516442706393682478637392413) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967741434644425536245102120509121047760937190591725585616690534889294991842912421078057607444516442706393682478637392413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967741434644425536245102120509121047760937190591725585616690534889294991842912421078057607444516442706393682478637392413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P08AtanDown ^ 2)) * q11EdgeS002G016082P08AtanH1)) = q11EdgeS002G016082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P08AtanDown ^ 2) 0 5 q11EdgeS002G016082P08AtanH1 q11EdgeS002G016082P08AtanH0 q11EdgeS002G016082P08AtanH1_exact hBridge33
theorem q11EdgeS002G016082P08AtanP0_exact : (q11EdgeS002G016082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_651f54584a86096f : q11EdgeS002G016082P08AtanP1 = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanP1_exact : (q11EdgeS002G016082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G016082P08AtanP1 = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_651f54584a86096f
  have hBridge2 : q11EdgeS002G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge10 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2934489485559738125889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P08AtanP0 * (q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2934489485559738125889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2934489485559738125889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P08AtanP0 * (q11EdgeS002G016082P08AtanDown ^ 2)) = q11EdgeS002G016082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08AtanDown ^ 2) 0 q11EdgeS002G016082P08AtanP0 q11EdgeS002G016082P08AtanP1 q11EdgeS002G016082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b631e21e27c46b89 : q11EdgeS002G016082P08AtanP2 = N3.frac (8611228540860656514863060323903730012040321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanP2_exact : (q11EdgeS002G016082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G016082P08AtanP2 = N3.frac (8611228540860656514863060323903730012040321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b631e21e27c46b89
  have hBridge2 : q11EdgeS002G016082P08AtanP1 = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_651f54584a86096f
  have hBridge3 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge10 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2934489485559738125889 : Int) * (2934489485559738125889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8611228540860656514863060323903730012040321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P08AtanP1 * (q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (8611228540860656514863060323903730012040321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8611228540860656514863060323903730012040321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8611228540860656514863060323903730012040321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P08AtanP1 * (q11EdgeS002G016082P08AtanDown ^ 2)) = q11EdgeS002G016082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08AtanDown ^ 2) 1 q11EdgeS002G016082P08AtanP1 q11EdgeS002G016082P08AtanP2 q11EdgeS002G016082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_762703b384edbb85 : q11EdgeS002G016082P08AtanP3 = N3.frac (25269559610907522318125608672139797531788272515920777681641970369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanP3_exact : (q11EdgeS002G016082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G016082P08AtanP3 = N3.frac (25269559610907522318125608672139797531788272515920777681641970369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_762703b384edbb85
  have hBridge2 : q11EdgeS002G016082P08AtanP2 = N3.frac (8611228540860656514863060323903730012040321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b631e21e27c46b89
  have hBridge3 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge10 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8611228540860656514863060323903730012040321 : Int) * (2934489485559738125889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (25269559610907522318125608672139797531788272515920777681641970369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P08AtanP2 * (q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (25269559610907522318125608672139797531788272515920777681641970369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25269559610907522318125608672139797531788272515920777681641970369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (25269559610907522318125608672139797531788272515920777681641970369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P08AtanP2 * (q11EdgeS002G016082P08AtanDown ^ 2)) = q11EdgeS002G016082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08AtanDown ^ 2) 2 q11EdgeS002G016082P08AtanP2 q11EdgeS002G016082P08AtanP3 q11EdgeS002G016082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e36cbf8401c8935d : q11EdgeS002G016082P08AtanP4 = N3.frac (74153256982933151488592168142459117360502575062139092760611342597229764739629329783041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanP4_exact : (q11EdgeS002G016082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G016082P08AtanP4 = N3.frac (74153256982933151488592168142459117360502575062139092760611342597229764739629329783041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e36cbf8401c8935d
  have hBridge2 : q11EdgeS002G016082P08AtanP3 = N3.frac (25269559610907522318125608672139797531788272515920777681641970369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_762703b384edbb85
  have hBridge3 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge10 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25269559610907522318125608672139797531788272515920777681641970369 : Int) * (2934489485559738125889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (74153256982933151488592168142459117360502575062139092760611342597229764739629329783041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P08AtanP3 * (q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (74153256982933151488592168142459117360502575062139092760611342597229764739629329783041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74153256982933151488592168142459117360502575062139092760611342597229764739629329783041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (74153256982933151488592168142459117360502575062139092760611342597229764739629329783041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P08AtanP3 * (q11EdgeS002G016082P08AtanDown ^ 2)) = q11EdgeS002G016082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08AtanDown ^ 2) 3 q11EdgeS002G016082P08AtanP3 q11EdgeS002G016082P08AtanP4 q11EdgeS002G016082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aff4ffd2aca61236 : q11EdgeS002G016082P08AtanP5 = N3.frac (217601952936426562593378219539791372695878997554439205069893890524570654980755533324419640925181500315248449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanP5_exact : (q11EdgeS002G016082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G016082P08AtanP5 = N3.frac (217601952936426562593378219539791372695878997554439205069893890524570654980755533324419640925181500315248449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aff4ffd2aca61236
  have hBridge2 : q11EdgeS002G016082P08AtanP4 = N3.frac (74153256982933151488592168142459117360502575062139092760611342597229764739629329783041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e36cbf8401c8935d
  have hBridge3 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge10 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74153256982933151488592168142459117360502575062139092760611342597229764739629329783041 : Int) * (2934489485559738125889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (217601952936426562593378219539791372695878997554439205069893890524570654980755533324419640925181500315248449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P08AtanP4 * (q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (217601952936426562593378219539791372695878997554439205069893890524570654980755533324419640925181500315248449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217601952936426562593378219539791372695878997554439205069893890524570654980755533324419640925181500315248449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (217601952936426562593378219539791372695878997554439205069893890524570654980755533324419640925181500315248449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P08AtanP4 * (q11EdgeS002G016082P08AtanDown ^ 2)) = q11EdgeS002G016082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08AtanDown ^ 2) 4 q11EdgeS002G016082P08AtanP4 q11EdgeS002G016082P08AtanP5 q11EdgeS002G016082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1f40029a7a53f349 : q11EdgeS002G016082P08AtanP6 = N3.frac (638550642929208730731384500374235198436327444170684597994000126708303074718904103421369855606698120041664177806689194532673996161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanP6_exact : (q11EdgeS002G016082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G016082P08AtanP6 = N3.frac (638550642929208730731384500374235198436327444170684597994000126708303074718904103421369855606698120041664177806689194532673996161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f40029a7a53f349
  have hBridge2 : q11EdgeS002G016082P08AtanP5 = N3.frac (217601952936426562593378219539791372695878997554439205069893890524570654980755533324419640925181500315248449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aff4ffd2aca61236
  have hBridge3 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54170928417 : Int) * (-54170928417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2934489485559738125889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P08AtanDown ^ 2) = (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanDown) := pow_two q11EdgeS002G016082P08AtanDown
  have hBridge10 : (q11EdgeS002G016082P08AtanDown ^ 2) = N3.frac (2934489485559738125889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217601952936426562593378219539791372695878997554439205069893890524570654980755533324419640925181500315248449 : Int) * (2934489485559738125889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (638550642929208730731384500374235198436327444170684597994000126708303074718904103421369855606698120041664177806689194532673996161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P08AtanP5 * (q11EdgeS002G016082P08AtanDown ^ 2)) = N3.frac (638550642929208730731384500374235198436327444170684597994000126708303074718904103421369855606698120041664177806689194532673996161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (638550642929208730731384500374235198436327444170684597994000126708303074718904103421369855606698120041664177806689194532673996161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (638550642929208730731384500374235198436327444170684597994000126708303074718904103421369855606698120041664177806689194532673996161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P08AtanP5 * (q11EdgeS002G016082P08AtanDown ^ 2)) = q11EdgeS002G016082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P08AtanDown ^ 2) 5 q11EdgeS002G016082P08AtanP5 q11EdgeS002G016082P08AtanP6 q11EdgeS002G016082P08AtanP5_exact hBridge19
def q11EdgeS002G016082P08AtanSeries : QI := ⟨((-205972210127839501541480791616377358900272984151036111591247287068194039431863137223245022813695239305920558007163333401833412708816287045096897337455258657 : Rat) / (5005 * 2 ^ 507)), ((-205972210125905597093457962843608383909394795090316441588159445955342166054407560672668498133149897352417649463624215285199432892200706423530989572895298527 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G016082P08AtanShifted : QI := ⟨((29350658419476026475208720343139903452349254158788436479897309950571994101162257303332227666748198543637495886607070468843306075480102692160583678373752209974121382180783 : Rat) / (477313995361328125 * 2 ^ 507)), ((29350658419660457975855021487821275488910141376831853098706054403392383985245502400939910752304488537608723994768467696617760946395948638410411792981283964125596218132561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G016082P08AtanPositive : QI := ⟨((284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159 : Rat) / (477313995361328125 * 2 ^ 507)), ((284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G016082P08AtanValue : QI := ⟨((782872588903 : Rat) / 549755813888), ((97859073613 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_70982b545668effa : q11EdgeS002G016082P08AtanSeries.lo = N3.frac (-205972210127839501541480791616377358900272984151036111591247287068194039431863137223245022813695239305920558007163333401833412708816287045096897337455258657) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6938657f0df12e3 : q11EdgeS002G016082P08AtanSeries.hi = N3.frac (-205972210125905597093457962843608383909394795090316441588159445955342166054407560672668498133149897352417649463624215285199432892200706423530989572895298527) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanSeries_exact : atser q11EdgeS002G016082P08AtanRatio = q11EdgeS002G016082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082P08AtanRatio q11EdgeS002G016082P08AtanDown q11EdgeS002G016082P08AtanUp q11EdgeS002G016082P08AtanH0 q11EdgeS002G016082P08AtanP6 q11EdgeS002G016082P08AtanSeries
    q11EdgeS002G016082P08AtanDown_exact q11EdgeS002G016082P08AtanUp_exact q11EdgeS002G016082P08AtanH0_exact q11EdgeS002G016082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P08AtanDown = N3.frac (-54170928417) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G016082P08AtanUp = N3.frac (-108341856833) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082P08AtanH0 = N3.frac (967741434644425536245102120509121047760937190591725585616690534889294991842912421078057607444516442706393682478637392413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_757d613ff88d042d
  have hBridge7 : q11EdgeS002G016082P08AtanP6 = N3.frac (638550642929208730731384500374235198436327444170684597994000126708303074718904103421369855606698120041664177806689194532673996161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f40029a7a53f349
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-54170928417 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54170928416 rfl
  have hBridge11 : q11EdgeS002G016082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-54170928417 : Int) * (967741434644425536245102120509121047760937190591725585616690534889294991842912421078057607444516442706393682478637392413 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-52423451982288059572020265936954503873845766680377452570949147765929440022719007671019620622279186517027533921771293316104161900221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanH0) = N3.frac (-52423451982288059572020265936954503873845766680377452570949147765929440022719007671019620622279186517027533921771293316104161900221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G016082P08AtanDown) = N3.frac (54170928417) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-54170928417) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (54170928417 : Int) * (638550642929208730731384500374235198436327444170684597994000126708303074718904103421369855606698120041664177806689194532673996161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (34590881168747493350901257825076004645616084310542719287817402659404415700138756583126591236152069966505463233519320420796870813634863807137 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G016082P08AtanDown) * q11EdgeS002G016082P08AtanP6) = N3.frac (34590881168747493350901257825076004645616084310542719287817402659404415700138756583126591236152069966505463233519320420796870813634863807137) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34590881168747493350901257825076004645616084310542719287817402659404415700138756583126591236152069966505463233519320420796870813634863807137 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (34590881168747493350901257825076004645616084310542719287817402659404415700138756583126591236152069966505463233519320420796870813634863807137 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G016082P08AtanDown) * q11EdgeS002G016082P08AtanP6) / (13 : Rat)) = N3.frac (34590881168747493350901257825076004645616084310542719287817402659404415700138756583126591236152069966505463233519320420796870813634863807137) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-52423451982288059572020265936954503873845766680377452570949147765929440022719007671019620622279186517027533921771293316104161900221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (34590881168747493350901257825076004645616084310542719287817402659404415700138756583126591236152069966505463233519320420796870813634863807137 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-205972210127839501541480791616377358900272984151036111591247287068194039431863137223245022813695239305920558007163333401833412708816287045096897337455258657 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanH0) - (((-q11EdgeS002G016082P08AtanDown) * q11EdgeS002G016082P08AtanP6) / (13 : Rat))) = N3.frac (-205972210127839501541480791616377358900272984151036111591247287068194039431863137223245022813695239305920558007163333401833412708816287045096897337455258657) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-52423451982288059572020265936954503873845766680377452570949147765929440022719007671019620622279186517027533921771293316104161900221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (34590881168747493350901257825076004645616084310542719287817402659404415700138756583126591236152069966505463233519320420796870813634863807137 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-205972210127812866562980856046497164931747675627458987206328169174342420031815395823155915971126231830668720913289124195143602832092273454570398492323763167 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanH0) + (((-q11EdgeS002G016082P08AtanDown) * q11EdgeS002G016082P08AtanP6) / (13 : Rat))) = N3.frac (-205972210127812866562980856046497164931747675627458987206328169174342420031815395823155915971126231830668720913289124195143602832092273454570398492323763167) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-108341856833 : Int) * 549755813888 - (-54170928417 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G016082P08AtanUp - q11EdgeS002G016082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-205972210127812866562980856046497164931747675627458987206328169174342420031815395823155915971126231830668720913289124195143602832092273454570398492323763167 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-205972210125905597093457962843608383909394795090316441588159445955342166054407560672668498133149897352417649463624215285199432892200706423530989572895298527 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanH0) + (((-q11EdgeS002G016082P08AtanDown) * q11EdgeS002G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P08AtanUp - q11EdgeS002G016082P08AtanDown)) = N3.frac (-205972210125905597093457962843608383909394795090316441588159445955342166054407560672668498133149897352417649463624215285199432892200706423530989572895298527) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G016082P08AtanSeries.lo = N3.frac (-205972210127839501541480791616377358900272984151036111591247287068194039431863137223245022813695239305920558007163333401833412708816287045096897337455258657) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_70982b545668effa
  have hBridge53 : q11EdgeS002G016082P08AtanSeries.hi = N3.frac (-205972210125905597093457962843608383909394795090316441588159445955342166054407560672668498133149897352417649463624215285199432892200706423530989572895298527) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6938657f0df12e3
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-205972210127839501541480791616377358900272984151036111591247287068194039431863137223245022813695239305920558007163333401833412708816287045096897337455258657 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-205972210127839501541480791616377358900272984151036111591247287068194039431863137223245022813695239305920558007163333401833412708816287045096897337455258657 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanH0) - (((-q11EdgeS002G016082P08AtanDown) * q11EdgeS002G016082P08AtanP6) / (13 : Rat))) = q11EdgeS002G016082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-205972210125905597093457962843608383909394795090316441588159445955342166054407560672668498133149897352417649463624215285199432892200706423530989572895298527 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-205972210125905597093457962843608383909394795090316441588159445955342166054407560672668498133149897352417649463624215285199432892200706423530989572895298527 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G016082P08AtanDown * q11EdgeS002G016082P08AtanH0) + (((-q11EdgeS002G016082P08AtanDown) * q11EdgeS002G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P08AtanUp - q11EdgeS002G016082P08AtanDown)) = q11EdgeS002G016082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_15b67e9b9d58b988 : q11EdgeS002G016082P08AtanShifted.lo = N3.frac (29350658419476026475208720343139903452349254158788436479897309950571994101162257303332227666748198543637495886607070468843306075480102692160583678373752209974121382180783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a4bf3ac28b89afe : q11EdgeS002G016082P08AtanShifted.hi = N3.frac (29350658419660457975855021487821275488910141376831853098706054403392383985245502400939910752304488537608723994768467696617760946395948638410411792981283964125596218132561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanShifted_exact : atanS q11EdgeS002G016082P08AtanReduced = q11EdgeS002G016082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082P08AtanReduced q11EdgeS002G016082P08AtanRatio q11EdgeS002G016082P08AtanIndex q11EdgeS002G016082P08AtanSeries q11EdgeS002G016082P08AtanShifted
    q11EdgeS002G016082P08AtanIndex_exact q11EdgeS002G016082P08AtanRatio_exact q11EdgeS002G016082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G016082P08AtanSeries.lo = N3.frac (-205972210127839501541480791616377358900272984151036111591247287068194039431863137223245022813695239305920558007163333401833412708816287045096897337455258657) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_70982b545668effa
  have hBridge9 : q11EdgeS002G016082P08AtanSeries.hi = N3.frac (-205972210125905597093457962843608383909394795090316441588159445955342166054407560672668498133149897352417649463624215285199432892200706423530989572895298527) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6938657f0df12e3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-205972210127839501541480791616377358900272984151036111591247287068194039431863137223245022813695239305920558007163333401833412708816287045096897337455258657 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (29350658419476026475208720343139903452349254158788436479897309950571994101162257303332227666748198543637495886607070468843306075480102692160583678373752209974121382180783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G016082P08AtanSeries.lo) = N3.frac (29350658419476026475208720343139903452349254158788436479897309950571994101162257303332227666748198543637495886607070468843306075480102692160583678373752209974121382180783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-205972210125905597093457962843608383909394795090316441588159445955342166054407560672668498133149897352417649463624215285199432892200706423530989572895298527 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (29350658419660457975855021487821275488910141376831853098706054403392383985245502400939910752304488537608723994768467696617760946395948638410411792981283964125596218132561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G016082P08AtanSeries.hi) = N3.frac (29350658419660457975855021487821275488910141376831853098706054403392383985245502400939910752304488537608723994768467696617760946395948638410411792981283964125596218132561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G016082P08AtanShifted.lo = N3.frac (29350658419476026475208720343139903452349254158788436479897309950571994101162257303332227666748198543637495886607070468843306075480102692160583678373752209974121382180783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15b67e9b9d58b988
  have hBridge21 : q11EdgeS002G016082P08AtanShifted.hi = N3.frac (29350658419660457975855021487821275488910141376831853098706054403392383985245502400939910752304488537608723994768467696617760946395948638410411792981283964125596218132561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a4bf3ac28b89afe
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (29350658419476026475208720343139903452349254158788436479897309950571994101162257303332227666748198543637495886607070468843306075480102692160583678373752209974121382180783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (29350658419476026475208720343139903452349254158788436479897309950571994101162257303332227666748198543637495886607070468843306075480102692160583678373752209974121382180783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G016082P08AtanSeries.lo) = q11EdgeS002G016082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (29350658419660457975855021487821275488910141376831853098706054403392383985245502400939910752304488537608723994768467696617760946395948638410411792981283964125596218132561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (29350658419660457975855021487821275488910141376831853098706054403392383985245502400939910752304488537608723994768467696617760946395948638410411792981283964125596218132561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G016082P08AtanSeries.hi) = q11EdgeS002G016082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G016082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_842caf01fb7cdcaa : q11EdgeS002G016082P08AtanPositive.lo = N3.frac (284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c14c3eb67fb92f8f : q11EdgeS002G016082P08AtanPositive.hi = N3.frac (284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P08AtanPositive_exact : atanP q11EdgeS002G016082P08AtanMagnitude = q11EdgeS002G016082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082P08AtanMagnitude q11EdgeS002G016082P08AtanReduced q11EdgeS002G016082P08AtanShifted q11EdgeS002G016082P08AtanPositive
    q11EdgeS002G016082P08AtanReduced_exact q11EdgeS002G016082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P08AtanMagnitude = N3.frac (89742295614992761991) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (89742295614992761991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76476392883742761990 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082P08AtanShifted.lo = N3.frac (29350658419476026475208720343139903452349254158788436479897309950571994101162257303332227666748198543637495886607070468843306075480102692160583678373752209974121382180783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15b67e9b9d58b988
  have hBridge24 : q11EdgeS002G016082P08AtanShifted.hi = N3.frac (29350658419660457975855021487821275488910141376831853098706054403392383985245502400939910752304488537608723994768467696617760946395948638410411792981283964125596218132561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a4bf3ac28b89afe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (29350658419660457975855021487821275488910141376831853098706054403392383985245502400939910752304488537608723994768467696617760946395948638410411792981283964125596218132561 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P08AtanShifted.hi) = N3.frac (284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (29350658419476026475208720343139903452349254158788436479897309950571994101162257303332227666748198543637495886607070468843306075480102692160583678373752209974121382180783 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P08AtanShifted.lo) = N3.frac (284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082P08AtanPositive.lo = N3.frac (284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_842caf01fb7cdcaa
  have hBridge46 : q11EdgeS002G016082P08AtanPositive.hi = N3.frac (284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c14c3eb67fb92f8f
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P08AtanShifted.hi) = q11EdgeS002G016082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P08AtanShifted.lo) = q11EdgeS002G016082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082P08AtanValue_exact : atanI q11EdgeS002G016082P08AtanArgument = q11EdgeS002G016082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082P08AtanArgument q11EdgeS002G016082P08AtanMagnitude q11EdgeS002G016082P08AtanPositive q11EdgeS002G016082P08AtanValue
    q11EdgeS002G016082P08AtanMagnitude_exact q11EdgeS002G016082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P08AtanArgument = N3.frac (89742295614992761991) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (89742295614992761991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89742295614992761991 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P08AtanPositive.lo = N3.frac (284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_842caf01fb7cdcaa
  have hBridge10 : q11EdgeS002G016082P08AtanPositive.hi = N3.frac (284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c14c3eb67fb92f8f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1565745177806 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185097343636415539593074347792866192422800641669077631266134531449528539271818718314385603117449576766641900731858952435543248304973996147987147060490372440225656428560384 rfl
  have hInt13 : (284795567959198278596043967062870435352689153516993105640006270990930222815219743538304419050482612041366384864794426921576537223359532256325696225391857096848320336394159 : Int) * 1099511627776 < ((1565745177806 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14894355491028186718156297136603213788677549742611080542506500011911275803930746373001687069209972873741251783502841453630730808943928561875026774773627559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G016082P08AtanPositive.lo) = N3.frac (1565745177806) 1099511627776 := root129_rdn_cert (1565745177806 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1565745177808 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187890225097222774150469607599007308237867632322194388471802609968038762578221482723905591985545422888940166178485648690562579687481042088495913294944971359772639003410431 rfl
  have hInt17 : (284795567959382710097690226703189026020806193959683869289872406400809056258346193793219301211417649358774549423889121897552907856852187172021394235568978474549106041522257 : Int) * 1099511627776 ≤ (1565745177808 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12101474030220952160761037330462097973610559089494323336838421493401052497527981963481698201114126751442986336876145198611399426436882621366260540319028640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G016082P08AtanPositive.hi) = N3.frac (1565745177808) 1099511627776 := root129_rup_cert (1565745177808 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082P08AtanValue.lo = N3.frac (782872588903) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G016082P08AtanValue.hi = N3.frac (97859073613) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1565745177806 : Int) * 549755813888 = (782872588903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082P08AtanPositive.lo) = q11EdgeS002G016082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1565745177808 : Int) * 68719476736 = (97859073613 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082P08AtanPositive.hi) = q11EdgeS002G016082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082P08 : EV := ⟨⟨((-202715994739 : Rat) / 274877906944), ((-101357997103 : Rat) / 137438953472)⟩, ⟨((316564672411 : Rat) / 2199023255552), ((79141169035 : Rat) / 549755813888)⟩, ⟨((782872588903 : Rat) / 549755813888), ((97859073613 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G016082P08AtU_exact : edge q11EdgeS002G016082P08U q11EdgeS002G016082Y = q11EdgeS002G016082P08 := by
  refine q11Edge082_exact q11EdgeS002G016082P08U q11EdgeS002G016082Y q11EdgeS002G016082P08LogArgument q11EdgeS002G016082P08AtanArgument q11EdgeS002G016082P08LogValue q11EdgeS002G016082P08AtanValue q11EdgeS002G016082P08
    q11EdgeS002G016082P08LogArgument_exact q11EdgeS002G016082P08AtanArgument_exact q11EdgeS002G016082P08LogValue_exact q11EdgeS002G016082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P08U = N3.frac (89742295614992761991) (78554548910875045000) := rfl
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
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (89742295614992761991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89742295614992761991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082P08LogValue.lo = N3.frac (316564672411) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G016082P08LogValue.hi = N3.frac (79141169035) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316564672411 : Int) * (2199023255552 : Int) = (316564672411 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.lo) = N3.frac (316564672411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79141169035 : Int) * (549755813888 : Int) = (79141169035 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.hi) = N3.frac (79141169035) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082P08AtanValue.lo = N3.frac (782872588903) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G016082P08AtanValue.hi = N3.frac (97859073613) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316564672411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882458583141 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1882458583141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89742295614992761991 : Int) * (-1882458583141 : Int) * (172743279884411257352974499840000 : Int) = (-168936154651220051974548098193731 : Int) * 78554548910875045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.lo) - (1 : Rat))) = N3.frac (-168936154651220051974548098193731) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (782872588903 : Int) * (539822749638785179228045312 : Int) = (129818895191863326766484375 : Int) * 15710909782175009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082P08AtanValue.lo) = N3.frac (129818895191863326766484375) (539822749638785179228045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-168936154651220051974548098193731 : Int) * 539822749638785179228045312 + (129818895191863326766484375 : Int) * 172743279884411257352974499840000) * (172743279884411257352974499840000 : Int) = (-127394108189823787409273098193731 : Int) * 172743279884411257352974499840000 * 539822749638785179228045312 := rfl
  have hBridge57 : ((q11EdgeS002G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P08AtanValue.lo)) = N3.frac (-127394108189823787409273098193731) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79141169035 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470614644853 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470614644853) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89742295614992761991 : Int) * (-470614644853 : Int) * (43185819971102814338243624960000 : Int) = (-42234038579142757906560022182323 : Int) * 78554548910875045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.hi) - (1 : Rat))) = N3.frac (-42234038579142757906560022182323) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67477843704848147403505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (97859073613 : Int) * (67477843704848147403505664 : Int) = (16227361899003643818828125 : Int) * 15710909782175009 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082P08AtanValue.hi) = N3.frac (16227361899003643818828125) (67477843704848147403505664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67477843704848147403505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-42234038579142757906560022182323 : Int) * 67477843704848147403505664 + (16227361899003643818828125 : Int) * 43185819971102814338243624960000) * (43185819971102814338243624960000 : Int) = (-31848526963780425862510022182323 : Int) * 43185819971102814338243624960000 * 67477843704848147403505664 := rfl
  have hBridge77 : ((q11EdgeS002G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P08AtanValue.hi)) = N3.frac (-31848526963780425862510022182323) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172743279884411257352974499840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-810863978956 : Int) * 172743279884411257352974499840000 ≤ (-127394108189823787409273098193731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118662601736576990350528158367744 rfl
  have hInt80 : (-127394108189823787409273098193731 : Int) * 1099511627776 < ((-810863978956 : Int)+1) * 172743279884411257352974499840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54080678147834267002446341472255 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P08AtanValue.lo))) = N3.frac (-810863978956) 1099511627776 := root129_rdn_cert (-810863978956 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43185819971102814338243624960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-810863976824 : Int)-1) * 43185819971102814338243624960000 < (-31848526963780425862510022182323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2891580522973157969601968996351 rfl
  have hInt84 : (-31848526963780425862510022182323 : Int) * 1099511627776 ≤ (-810863976824 : Int) * 43185819971102814338243624960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40294239448129656368641655963648 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P08AtanValue.hi))) = N3.frac (-810863976824) 1099511627776 := root129_rup_cert (-810863976824 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082P08.g.lo = N3.frac (-202715994739) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-810863978956 : Int) * 274877906944 = (-202715994739 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P08AtanValue.lo))) = q11EdgeS002G016082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082P08.g.hi = N3.frac (-101357997103) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-810863976824 : Int) * 137438953472 = (-101357997103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P08AtanValue.hi))) = q11EdgeS002G016082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082P08.l.lo = N3.frac (316564672411) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316564672411 : Int) * 2199023255552 = (316564672411 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.lo) = q11EdgeS002G016082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082P08.l.hi = N3.frac (79141169035) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79141169035 : Int) * 549755813888 = (79141169035 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P08LogValue.hi) = q11EdgeS002G016082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082P08.a.lo = N3.frac (782872588903) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (782872588903 : Int) * 549755813888 = (782872588903 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G016082P08AtanValue.lo = q11EdgeS002G016082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082P08.a.hi = N3.frac (97859073613) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (97859073613 : Int) * 68719476736 = (97859073613 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G016082P08AtanValue.hi = q11EdgeS002G016082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082P08_exact : edge (q11EdgeS002G016082X - pinnedEdge 8) q11EdgeS002G016082Y = q11EdgeS002G016082P08 := by
  rw [q11EdgeS002G016082P08U_exact]
  exact q11EdgeS002G016082P08AtU_exact

end Li2Lean.P0.Q11Data
end
