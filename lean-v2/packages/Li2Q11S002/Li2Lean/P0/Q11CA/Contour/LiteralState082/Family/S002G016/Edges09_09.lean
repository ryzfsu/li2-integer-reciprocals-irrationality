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
def q11EdgeS002G016082F00U : Rat := ((227212756209024090741 : Rat) / 78554548910875045000)
def q11EdgeS002G016082F00LogArgument : Rat := ((51801620759376401708731017402101801929081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082F00AtanArgument : Rat := ((227212756209024090741 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082F00U_exact : q11EdgeS002G016082X + frequencyEdge 0 = q11EdgeS002G016082F00U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 2 + (1 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (227212756209024090741 : Int) * 78554548910875045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G016082X + frequencyEdge 0) = N3.frac (227212756209024090741) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082F00U = N3.frac (227212756209024090741) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227212756209024090741 : Int) * 78554548910875045000 = (227212756209024090741 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X + frequencyEdge 0) = q11EdgeS002G016082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082F00LogArgument_exact : q11EdgeS002G016082F00U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082F00LogArgument := by
  have hBridge1 : q11EdgeS002G016082F00U = N3.frac (227212756209024090741) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227212756209024090741 : Int) * (227212756209024090741 : Int) * (6170817154591059718602667603752025000000 : Int) = (51625636584101415499004454902101801929081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082F00U * q11EdgeS002G016082F00U) = N3.frac (51625636584101415499004454902101801929081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00U ^ 2) = (q11EdgeS002G016082F00U * q11EdgeS002G016082F00U) := pow_two q11EdgeS002G016082F00U
  have hBridge8 : (q11EdgeS002G016082F00U ^ 2) = N3.frac (51625636584101415499004454902101801929081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((51625636584101415499004454902101801929081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (51801620759376401708731017402101801929081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082F00U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (51801620759376401708731017402101801929081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082F00LogArgument = N3.frac (51801620759376401708731017402101801929081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51801620759376401708731017402101801929081 : Int) * 6170817154591059718602667603752025000000 = (51801620759376401708731017402101801929081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082F00U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082F00AtanArgument_exact : q11EdgeS002G016082F00U / q11EdgeS002G016082Y = q11EdgeS002G016082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G016082F00U = N3.frac (227212756209024090741) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227212756209024090741 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (227212756209024090741 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082F00U / q11EdgeS002G016082Y) = N3.frac (227212756209024090741) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082F00AtanArgument = N3.frac (227212756209024090741) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227212756209024090741 : Int) * 13265902731250000000 = (227212756209024090741 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082F00U / q11EdgeS002G016082Y) = q11EdgeS002G016082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082F00LogK : Int := 3
def q11EdgeS002G016082F00LogDown : Rat := ((288436699993 : Rat) / 274877906944)
def q11EdgeS002G016082F00LogUp : Rat := ((1153746799973 : Rat) / 1099511627776)
def q11EdgeS002G016082F00LogY : Rat := ((13558793049 : Rat) / 563314606937)
theorem q11EdgeS002G016082F00LogK_exact : logRed q11EdgeS002G016082F00LogArgument = q11EdgeS002G016082F00LogK := by
  have hBridge1 : q11EdgeS002G016082F00LogArgument = N3.frac (51801620759376401708731017402101801929081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2984857010077770573120334920350049434679 : Int) * 51801620759376401708731017402101801929081 + (25056718905044516634008654304912509850388 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082F00LogArgument.num = (51801620759376401708731017402101801929081 : Int) ∧ q11EdgeS002G016082F00LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (-2984857010077770573120334920350049434679) (25056718905044516634008654304912509850388) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51801620759376401708731017402101801929081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51801620759376401708731017402101801929081 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51801620759376401708731017402101801929081 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6170817154591059718602667603752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6170817154591059718602667603752025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6170817154591059718602667603752025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49366537236728477748821340830016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51801620759376401708731017402101801929081 : Int) * 1 * (49366537236728477748821340830016200000000 : Int) = (51801620759376401708731017402101801929081 : Int) * 6170817154591059718602667603752025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082F00LogArgument / pow2z (3 : Int)) = N3.frac (51801620759376401708731017402101801929081) (49366537236728477748821340830016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49366537236728477748821340830016200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49366537236728477748821340830016199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51801620759376401708731017402101801929081 : Int) * 3 ≤ (4 : Int) * 49366537236728477748821340830016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42061286668784705869092311113759394212757 rfl
  have hBridge42 : (q11EdgeS002G016082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49366537236728477748821340830016200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49366537236728477748821340830016199999999 rfl
  have hInt45 : (2 : Int) * 49366537236728477748821340830016200000000 ≤ (51801620759376401708731017402101801929081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56671787804672249628550370546273005787243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G016082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G016082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51801620759376401708731017402101801929081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G016082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G016082F00LogDown_exact : rdn (q11EdgeS002G016082F00LogArgument / pow2z q11EdgeS002G016082F00LogK) = q11EdgeS002G016082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F00LogArgument = N3.frac (51801620759376401708731017402101801929081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49366537236728477748821340830016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51801620759376401708731017402101801929081 : Int) * 1 * (49366537236728477748821340830016200000000 : Int) = (51801620759376401708731017402101801929081 : Int) * 6170817154591059718602667603752025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F00LogArgument / pow2z q11EdgeS002G016082F00LogK) = N3.frac (51801620759376401708731017402101801929081) (49366537236728477748821340830016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49366537236728477748821340830016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1153746799972 : Int) * 49366537236728477748821340830016200000000 ≤ (51801620759376401708731017402101801929081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2920028503080397751997807787040821753856 rfl
  have hInt18 : (51801620759376401708731017402101801929081 : Int) * 1099511627776 < ((1153746799972 : Int)+1) * 49366537236728477748821340830016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46446508733648079996823533042975378246143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082F00LogArgument / pow2z q11EdgeS002G016082F00LogK)) = N3.frac (1153746799972) 1099511627776 := root129_rdn_cert (1153746799972 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F00LogDown = N3.frac (288436699993) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153746799972 : Int) * 274877906944 = (288436699993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082F00LogArgument / pow2z q11EdgeS002G016082F00LogK)) = q11EdgeS002G016082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F00LogUp_exact : rup (q11EdgeS002G016082F00LogArgument / pow2z q11EdgeS002G016082F00LogK) = q11EdgeS002G016082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F00LogArgument = N3.frac (51801620759376401708731017402101801929081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49366537236728477748821340830016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51801620759376401708731017402101801929081 : Int) * 1 * (49366537236728477748821340830016200000000 : Int) = (51801620759376401708731017402101801929081 : Int) * 6170817154591059718602667603752025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F00LogArgument / pow2z q11EdgeS002G016082F00LogK) = N3.frac (51801620759376401708731017402101801929081) (49366537236728477748821340830016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49366537236728477748821340830016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1153746799973 : Int)-1) * 49366537236728477748821340830016200000000 < (51801620759376401708731017402101801929081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2920028503080397751997807787040821753855 rfl
  have hInt18 : (51801620759376401708731017402101801929081 : Int) * 1099511627776 ≤ (1153746799973 : Int) * 49366537236728477748821340830016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46446508733648079996823533042975378246144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082F00LogArgument / pow2z q11EdgeS002G016082F00LogK)) = N3.frac (1153746799973) 1099511627776 := root129_rup_cert (1153746799973 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F00LogUp = N3.frac (1153746799973) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153746799973 : Int) * 1099511627776 = (1153746799973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082F00LogArgument / pow2z q11EdgeS002G016082F00LogK)) = q11EdgeS002G016082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F00LogY_exact : logCoordinate q11EdgeS002G016082F00LogDown = q11EdgeS002G016082F00LogY := by
  have hBridge1 : q11EdgeS002G016082F00LogDown = N3.frac (288436699993) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((288436699993 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (13558793049 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082F00LogDown - (1 : Rat)) = N3.frac (13558793049) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((288436699993 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (563314606937 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082F00LogDown + (1 : Rat)) = N3.frac (563314606937) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13558793049 : Int) * 274877906944 * (563314606937 : Int) = (13558793049 : Int) * 274877906944 * (563314606937 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082F00LogDown - (1 : Rat)) / (q11EdgeS002G016082F00LogDown + (1 : Rat))) = N3.frac (13558793049) (563314606937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082F00LogDown = ((q11EdgeS002G016082F00LogDown - (1 : Rat)) / (q11EdgeS002G016082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082F00LogDown = N3.frac (13558793049) (563314606937) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt23 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13558793049 : Int) * 563314606937 = (13558793049 : Int) * 563314606937 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082F00LogDown = q11EdgeS002G016082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082F00LogH0 : Rat := ((1238952760656572330513486949851581661231845005333384554400334948370003924416633628058042496272797800189205767051011793228 : Rat) / 1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865)
def q11EdgeS002G016082F00LogH1 : Rat := ((3904989161310585046328680156917746578436766934130841339210200221521890958937730925474751435579489 : Rat) / 11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755)
def q11EdgeS002G016082F00LogH2 : Rat := ((2461368088214414199625662403811598460564759032636281024714399757185372768 : Rat) / 12301747430792221853731549439045663104125873467165809978858364883405040465)
def q11EdgeS002G016082F00LogH3 : Rat := ((1108134509820209879398217194705814681362937838935 : Rat) / 7753446174570330752541465205905479757061384045997)
def q11EdgeS002G016082F00LogH4 : Rat := ((3492211378094965390189268 : Rat) / 31415011292470094043674931)
def q11EdgeS002G016082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F00LogP1 : Rat := ((183840868945610716401 : Rat) / 317323346388586808521969)
def q11EdgeS002G016082F00LogP2 : Rat := ((33797465094677214680702979108412450392801 : Rat) / 100694106163251048734304742933837399442355636961)
def q11EdgeS002G016082F00LogP3 : Rat := ((6213355351164406507438290795547229527220310252992427463029201 : Rat) / 31952590729330446373328699841677047023703567447183922023008739956896209)
def q11EdgeS002G016082F00LogP4 : Rat := ((1142268646825924707900865203320521705755791398205005570719981108529537699192625601 : Rat) / 10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521)
def q11EdgeS002G016082F00LogP5 : Rat := ((209995660601804916650605034706865002398636340877746295277345495128389619660097465089737601857783182001 : Rat) / 3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849)
def q11EdgeS002G016082F00LogP6 : Rat := ((38605784719843365306488880333302907879043470874277854490450411995827275754448746666933736694764134180711880117694978698401 : Rat) / 1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681)
theorem q11EdgeS002G016082F00LogH6_exact : hsum (q11EdgeS002G016082F00LogY ^ 2) 6 0 = q11EdgeS002G016082F00LogH6 := by
  have hBridge1 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt2 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge6 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge8 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082F00LogH5_exact : hsum (q11EdgeS002G016082F00LogY ^ 2) 5 1 = q11EdgeS002G016082F00LogH5 := by
  have hBridge1 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt2 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge6 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge8 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183840868945610716401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317323346388586808521969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH6)) = q11EdgeS002G016082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 5 0 q11EdgeS002G016082F00LogH6 q11EdgeS002G016082F00LogH5 q11EdgeS002G016082F00LogH6_exact hBridge32
theorem q11EdgeS002G016082F00LogH4_exact : hsum (q11EdgeS002G016082F00LogY ^ 2) 4 2 = q11EdgeS002G016082F00LogH4 := by
  have hBridge1 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt2 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge6 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge8 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F00LogH4 = N3.frac (3492211378094965390189268) (31415011292470094043674931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3490556810274454893741659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183840868945610716401 : Int) * (1 : Int) * (3490556810274454893741659 : Int) = (183840868945610716401 : Int) * 317323346388586808521969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH5) = N3.frac (183840868945610716401) (3490556810274454893741659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3490556810274454893741659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31415011292470094043674931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3490556810274454893741659 + (183840868945610716401 : Int) * 9) * (31415011292470094043674931 : Int) = (3492211378094965390189268 : Int) * 9 * 3490556810274454893741659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH5)) = N3.frac (3492211378094965390189268) (31415011292470094043674931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31415011292470094043674931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31415011292470094043674931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3492211378094965390189268 : Int) * 31415011292470094043674931 = (3492211378094965390189268 : Int) * 31415011292470094043674931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH5)) = q11EdgeS002G016082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 4 1 q11EdgeS002G016082F00LogH5 q11EdgeS002G016082F00LogH4 q11EdgeS002G016082F00LogH5_exact hBridge32
theorem q11EdgeS002G016082F00LogH3_exact : hsum (q11EdgeS002G016082F00LogY ^ 2) 3 3 = q11EdgeS002G016082F00LogH3 := by
  have hBridge1 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt2 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge6 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge8 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F00LogH3 = N3.frac (1108134509820209879398217194705814681362937838935) (7753446174570330752541465205905479757061384045997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F00LogH4 = N3.frac (3492211378094965390189268) (31415011292470094043674931) := rfl
  have hInt19 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31415011292470094043674931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1107635167795761536077352172272211393865912006571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183840868945610716401 : Int) * (3492211378094965390189268 : Int) * (1107635167795761536077352172272211393865912006571 : Int) = (71334574921191902980717490514755356717976052 : Int) * 317323346388586808521969 * 31415011292470094043674931 := rfl
  have hBridge23 : ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH4) = N3.frac (71334574921191902980717490514755356717976052) (1107635167795761536077352172272211393865912006571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1107635167795761536077352172272211393865912006571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7753446174570330752541465205905479757061384045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1107635167795761536077352172272211393865912006571 + (71334574921191902980717490514755356717976052 : Int) * 7) * (7753446174570330752541465205905479757061384045997 : Int) = (1108134509820209879398217194705814681362937838935 : Int) * 7 * 1107635167795761536077352172272211393865912006571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH4)) = N3.frac (1108134509820209879398217194705814681362937838935) (7753446174570330752541465205905479757061384045997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7753446174570330752541465205905479757061384045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7753446174570330752541465205905479757061384045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1108134509820209879398217194705814681362937838935 : Int) * 7753446174570330752541465205905479757061384045997 = (1108134509820209879398217194705814681362937838935 : Int) * 7753446174570330752541465205905479757061384045997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH4)) = q11EdgeS002G016082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 3 2 q11EdgeS002G016082F00LogH4 q11EdgeS002G016082F00LogH3 q11EdgeS002G016082F00LogH4_exact hBridge32
theorem q11EdgeS002G016082F00LogH2_exact : hsum (q11EdgeS002G016082F00LogY ^ 2) 2 4 = q11EdgeS002G016082F00LogH2 := by
  have hBridge1 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt2 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge6 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge8 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F00LogH2 = N3.frac (2461368088214414199625662403811598460564759032636281024714399757185372768) (12301747430792221853731549439045663104125873467165809978858364883405040465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F00LogH3 = N3.frac (1108134509820209879398217194705814681362937838935) (7753446174570330752541465205905479757061384045997) := rfl
  have hInt19 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7753446174570330752541465205905479757061384045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2460349486158444370746309887809132620825174693433161995771672976681008093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183840868945610716401 : Int) * (1108134509820209879398217194705814681362937838935 : Int) * (2460349486158444370746309887809132620825174693433161995771672976681008093 : Int) = (203720411193965775870503200493167947916867840623805788545356100872935 : Int) * 317323346388586808521969 * 7753446174570330752541465205905479757061384045997 := rfl
  have hBridge23 : ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH3) = N3.frac (203720411193965775870503200493167947916867840623805788545356100872935) (2460349486158444370746309887809132620825174693433161995771672976681008093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2460349486158444370746309887809132620825174693433161995771672976681008093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12301747430792221853731549439045663104125873467165809978858364883405040465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2460349486158444370746309887809132620825174693433161995771672976681008093 + (203720411193965775870503200493167947916867840623805788545356100872935 : Int) * 5) * (12301747430792221853731549439045663104125873467165809978858364883405040465 : Int) = (2461368088214414199625662403811598460564759032636281024714399757185372768 : Int) * 5 * 2460349486158444370746309887809132620825174693433161995771672976681008093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH3)) = N3.frac (2461368088214414199625662403811598460564759032636281024714399757185372768) (12301747430792221853731549439045663104125873467165809978858364883405040465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12301747430792221853731549439045663104125873467165809978858364883405040465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12301747430792221853731549439045663104125873467165809978858364883405040465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2461368088214414199625662403811598460564759032636281024714399757185372768 : Int) * 12301747430792221853731549439045663104125873467165809978858364883405040465 = (2461368088214414199625662403811598460564759032636281024714399757185372768 : Int) * 12301747430792221853731549439045663104125873467165809978858364883405040465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH3)) = q11EdgeS002G016082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 2 3 q11EdgeS002G016082F00LogH3 q11EdgeS002G016082F00LogH2 q11EdgeS002G016082F00LogH3_exact hBridge32
theorem q11EdgeS002G016082F00LogH1_exact : hsum (q11EdgeS002G016082F00LogY ^ 2) 1 5 = q11EdgeS002G016082F00LogH1 := by
  have hBridge1 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt2 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge6 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge8 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F00LogH1 = N3.frac (3904989161310585046328680156917746578436766934130841339210200221521890958937730925474751435579489) (11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F00LogH2 = N3.frac (2461368088214414199625662403811598460564759032636281024714399757185372768) (12301747430792221853731549439045663104125873467165809978858364883405040465) := rfl
  have hInt19 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12301747430792221853731549439045663104125873467165809978858364883405040465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3903631661166188042775299059834963797173316494798546484906858559093177476615574595231231286475585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183840868945610716401 : Int) * (2461368088214414199625662403811598460564759032636281024714399757185372768 : Int) * (3903631661166188042775299059834963797173316494798546484906858559093177476615574595231231286475585 : Int) = (452500048132334517793699027594260421150146444098284767780554142904494107385443414506716367968 : Int) * 317323346388586808521969 * 12301747430792221853731549439045663104125873467165809978858364883405040465 := rfl
  have hBridge23 : ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH2) = N3.frac (452500048132334517793699027594260421150146444098284767780554142904494107385443414506716367968) (3903631661166188042775299059834963797173316494798546484906858559093177476615574595231231286475585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3903631661166188042775299059834963797173316494798546484906858559093177476615574595231231286475585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3903631661166188042775299059834963797173316494798546484906858559093177476615574595231231286475585 + (452500048132334517793699027594260421150146444098284767780554142904494107385443414506716367968 : Int) * 3) * (11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755 : Int) = (3904989161310585046328680156917746578436766934130841339210200221521890958937730925474751435579489 : Int) * 3 * 3903631661166188042775299059834963797173316494798546484906858559093177476615574595231231286475585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH2)) = N3.frac (3904989161310585046328680156917746578436766934130841339210200221521890958937730925474751435579489) (11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3904989161310585046328680156917746578436766934130841339210200221521890958937730925474751435579489 : Int) * 11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755 = (3904989161310585046328680156917746578436766934130841339210200221521890958937730925474751435579489 : Int) * 11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH2)) = q11EdgeS002G016082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 1 4 q11EdgeS002G016082F00LogH2 q11EdgeS002G016082F00LogH1 q11EdgeS002G016082F00LogH2_exact hBridge32
theorem q11EdgeS002G016082F00LogH0_exact : hsum (q11EdgeS002G016082F00LogY ^ 2) 0 6 = q11EdgeS002G016082F00LogH0 := by
  have hBridge1 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt2 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge6 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge8 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F00LogH0 = N3.frac (1238952760656572330513486949851581661231845005333384554400334948370003924416633628058042496272797800189205767051011793228) (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F00LogH1 = N3.frac (3904989161310585046328680156917746578436766934130841339210200221521890958937730925474751435579489) (11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755) := rfl
  have hInt19 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183840868945610716401 : Int) * (3904989161310585046328680156917746578436766934130841339210200221521890958937730925474751435579489 : Int) * (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 : Int) = (239298866879509856956642417021811917893209584783490138877472966739266799297476339825011410129577262264058597957166363 : Int) * 317323346388586808521969 * 11710894983498564128325897179504891391519949484395639454720575677279532429846723785693693859426755 := rfl
  have hBridge23 : ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH1) = N3.frac (239298866879509856956642417021811917893209584783490138877472966739266799297476339825011410129577262264058597957166363) (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 + (239298866879509856956642417021811917893209584783490138877472966739266799297476339825011410129577262264058597957166363 : Int) * 1) * (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 : Int) = (1238952760656572330513486949851581661231845005333384554400334948370003924416633628058042496272797800189205767051011793228 : Int) * 1 * 1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH1)) = N3.frac (1238952760656572330513486949851581661231845005333384554400334948370003924416633628058042496272797800189205767051011793228) (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1238952760656572330513486949851581661231845005333384554400334948370003924416633628058042496272797800189205767051011793228 : Int) * 1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 = (1238952760656572330513486949851581661231845005333384554400334948370003924416633628058042496272797800189205767051011793228 : Int) * 1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F00LogY ^ 2) * q11EdgeS002G016082F00LogH1)) = q11EdgeS002G016082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 0 5 q11EdgeS002G016082F00LogH1 q11EdgeS002G016082F00LogH0 q11EdgeS002G016082F00LogH1_exact hBridge32
theorem q11EdgeS002G016082F00LogP0_exact : (q11EdgeS002G016082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F00LogP0 := by
  have hBridge1 : q11EdgeS002G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082F00LogP1_exact : (q11EdgeS002G016082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F00LogP1 := by
  have hBridge1 : q11EdgeS002G016082F00LogP1 = N3.frac (183840868945610716401) (317323346388586808521969) := rfl
  have hBridge2 : q11EdgeS002G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt4 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge8 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge10 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (183840868945610716401 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 1 * 317323346388586808521969 := rfl
  have hBridge15 : (q11EdgeS002G016082F00LogP0 * (q11EdgeS002G016082F00LogY ^ 2)) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183840868945610716401 : Int) * 317323346388586808521969 = (183840868945610716401 : Int) * 317323346388586808521969 := rfl
  have hBridge19 : (q11EdgeS002G016082F00LogP0 * (q11EdgeS002G016082F00LogY ^ 2)) = q11EdgeS002G016082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 0 q11EdgeS002G016082F00LogP0 q11EdgeS002G016082F00LogP1 q11EdgeS002G016082F00LogP0_exact hBridge19
theorem q11EdgeS002G016082F00LogP2_exact : (q11EdgeS002G016082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F00LogP2 := by
  have hBridge1 : q11EdgeS002G016082F00LogP2 = N3.frac (33797465094677214680702979108412450392801) (100694106163251048734304742933837399442355636961) := rfl
  have hBridge2 : q11EdgeS002G016082F00LogP1 = N3.frac (183840868945610716401) (317323346388586808521969) := rfl
  have hBridge3 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt4 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge8 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge10 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge9.trans hBridge8
  have hInt11 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100694106163251048734304742933837399442355636961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183840868945610716401 : Int) * (183840868945610716401 : Int) * (100694106163251048734304742933837399442355636961 : Int) = (33797465094677214680702979108412450392801 : Int) * 317323346388586808521969 * 317323346388586808521969 := rfl
  have hBridge15 : (q11EdgeS002G016082F00LogP1 * (q11EdgeS002G016082F00LogY ^ 2)) = N3.frac (33797465094677214680702979108412450392801) (100694106163251048734304742933837399442355636961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100694106163251048734304742933837399442355636961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100694106163251048734304742933837399442355636961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33797465094677214680702979108412450392801 : Int) * 100694106163251048734304742933837399442355636961 = (33797465094677214680702979108412450392801 : Int) * 100694106163251048734304742933837399442355636961 := rfl
  have hBridge19 : (q11EdgeS002G016082F00LogP1 * (q11EdgeS002G016082F00LogY ^ 2)) = q11EdgeS002G016082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 1 q11EdgeS002G016082F00LogP1 q11EdgeS002G016082F00LogP2 q11EdgeS002G016082F00LogP1_exact hBridge19
theorem q11EdgeS002G016082F00LogP3_exact : (q11EdgeS002G016082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F00LogP3 := by
  have hBridge1 : q11EdgeS002G016082F00LogP3 = N3.frac (6213355351164406507438290795547229527220310252992427463029201) (31952590729330446373328699841677047023703567447183922023008739956896209) := rfl
  have hBridge2 : q11EdgeS002G016082F00LogP2 = N3.frac (33797465094677214680702979108412450392801) (100694106163251048734304742933837399442355636961) := rfl
  have hBridge3 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt4 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge8 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge10 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge9.trans hBridge8
  have hInt11 : (100694106163251048734304742933837399442355636961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31952590729330446373328699841677047023703567447183922023008739956896209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33797465094677214680702979108412450392801 : Int) * (183840868945610716401 : Int) * (31952590729330446373328699841677047023703567447183922023008739956896209 : Int) = (6213355351164406507438290795547229527220310252992427463029201 : Int) * 100694106163251048734304742933837399442355636961 * 317323346388586808521969 := rfl
  have hBridge15 : (q11EdgeS002G016082F00LogP2 * (q11EdgeS002G016082F00LogY ^ 2)) = N3.frac (6213355351164406507438290795547229527220310252992427463029201) (31952590729330446373328699841677047023703567447183922023008739956896209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31952590729330446373328699841677047023703567447183922023008739956896209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31952590729330446373328699841677047023703567447183922023008739956896209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6213355351164406507438290795547229527220310252992427463029201 : Int) * 31952590729330446373328699841677047023703567447183922023008739956896209 = (6213355351164406507438290795547229527220310252992427463029201 : Int) * 31952590729330446373328699841677047023703567447183922023008739956896209 := rfl
  have hBridge19 : (q11EdgeS002G016082F00LogP2 * (q11EdgeS002G016082F00LogY ^ 2)) = q11EdgeS002G016082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 2 q11EdgeS002G016082F00LogP2 q11EdgeS002G016082F00LogP3 q11EdgeS002G016082F00LogP2_exact hBridge19
theorem q11EdgeS002G016082F00LogP4_exact : (q11EdgeS002G016082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F00LogP4 := by
  have hBridge1 : q11EdgeS002G016082F00LogP4 = N3.frac (1142268646825924707900865203320521705755791398205005570719981108529537699192625601) (10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521) := rfl
  have hBridge2 : q11EdgeS002G016082F00LogP3 = N3.frac (6213355351164406507438290795547229527220310252992427463029201) (31952590729330446373328699841677047023703567447183922023008739956896209) := rfl
  have hBridge3 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt4 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge8 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge10 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge9.trans hBridge8
  have hInt11 : (31952590729330446373328699841677047023703567447183922023008739956896209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6213355351164406507438290795547229527220310252992427463029201 : Int) * (183840868945610716401 : Int) * (10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521 : Int) = (1142268646825924707900865203320521705755791398205005570719981108529537699192625601 : Int) * 31952590729330446373328699841677047023703567447183922023008739956896209 * 317323346388586808521969 := rfl
  have hBridge15 : (q11EdgeS002G016082F00LogP3 * (q11EdgeS002G016082F00LogY ^ 2)) = N3.frac (1142268646825924707900865203320521705755791398205005570719981108529537699192625601) (10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1142268646825924707900865203320521705755791398205005570719981108529537699192625601 : Int) * 10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521 = (1142268646825924707900865203320521705755791398205005570719981108529537699192625601 : Int) * 10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521 := rfl
  have hBridge19 : (q11EdgeS002G016082F00LogP3 * (q11EdgeS002G016082F00LogY ^ 2)) = q11EdgeS002G016082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 3 q11EdgeS002G016082F00LogP3 q11EdgeS002G016082F00LogP4 q11EdgeS002G016082F00LogP3_exact hBridge19
theorem q11EdgeS002G016082F00LogP5_exact : (q11EdgeS002G016082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F00LogP5 := by
  have hBridge1 : q11EdgeS002G016082F00LogP5 = N3.frac (209995660601804916650605034706865002398636340877746295277345495128389619660097465089737601857783182001) (3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849) := rfl
  have hBridge2 : q11EdgeS002G016082F00LogP4 = N3.frac (1142268646825924707900865203320521705755791398205005570719981108529537699192625601) (10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521) := rfl
  have hBridge3 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt4 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge8 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge10 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge9.trans hBridge8
  have hInt11 : (10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1142268646825924707900865203320521705755791398205005570719981108529537699192625601 : Int) * (183840868945610716401 : Int) * (3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849 : Int) = (209995660601804916650605034706865002398636340877746295277345495128389619660097465089737601857783182001 : Int) * 10139303016016072838377400155415490382268354531944276584173658595047214224975518429172029315521 * 317323346388586808521969 := rfl
  have hBridge15 : (q11EdgeS002G016082F00LogP4 * (q11EdgeS002G016082F00LogY ^ 2)) = N3.frac (209995660601804916650605034706865002398636340877746295277345495128389619660097465089737601857783182001) (3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209995660601804916650605034706865002398636340877746295277345495128389619660097465089737601857783182001 : Int) * 3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849 = (209995660601804916650605034706865002398636340877746295277345495128389619660097465089737601857783182001 : Int) * 3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849 := rfl
  have hBridge19 : (q11EdgeS002G016082F00LogP4 * (q11EdgeS002G016082F00LogY ^ 2)) = q11EdgeS002G016082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 4 q11EdgeS002G016082F00LogP4 q11EdgeS002G016082F00LogP5 q11EdgeS002G016082F00LogP4_exact hBridge19
theorem q11EdgeS002G016082F00LogP6_exact : (q11EdgeS002G016082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F00LogP6 := by
  have hBridge1 : q11EdgeS002G016082F00LogP6 = N3.frac (38605784719843365306488880333302907879043470874277854490450411995827275754448746666933736694764134180711880117694978698401) (1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681) := rfl
  have hBridge2 : q11EdgeS002G016082F00LogP5 = N3.frac (209995660601804916650605034706865002398636340877746295277345495128389619660097465089737601857783182001) (3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849) := rfl
  have hBridge3 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hInt4 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge8 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge10 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge9.trans hBridge8
  have hInt11 : (3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209995660601804916650605034706865002398636340877746295277345495128389619660097465089737601857783182001 : Int) * (183840868945610716401 : Int) * (1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681 : Int) = (38605784719843365306488880333302907879043470874277854490450411995827275754448746666933736694764134180711880117694978698401 : Int) * 3217437563090111222484494305024830777438835833113249517562227208839648461343730264203162298344592786823225216761180849 * 317323346388586808521969 := rfl
  have hBridge15 : (q11EdgeS002G016082F00LogP5 * (q11EdgeS002G016082F00LogY ^ 2)) = N3.frac (38605784719843365306488880333302907879043470874277854490450411995827275754448746666933736694764134180711880117694978698401) (1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38605784719843365306488880333302907879043470874277854490450411995827275754448746666933736694764134180711880117694978698401 : Int) * 1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681 = (38605784719843365306488880333302907879043470874277854490450411995827275754448746666933736694764134180711880117694978698401 : Int) * 1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681 := rfl
  have hBridge19 : (q11EdgeS002G016082F00LogP5 * (q11EdgeS002G016082F00LogY ^ 2)) = q11EdgeS002G016082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00LogY ^ 2) 5 q11EdgeS002G016082F00LogP5 q11EdgeS002G016082F00LogP6 q11EdgeS002G016082F00LogP5_exact hBridge19
def q11EdgeS002G016082F00LogPositive : QI := ⟨((2339310129355 : Rat) / 1099511627776), ((2339310129357 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G016082F00LogPositive_exact : logPos q11EdgeS002G016082F00LogArgument q11EdgeS002G016082F00LogK = q11EdgeS002G016082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082F00LogArgument q11EdgeS002G016082F00LogK q11EdgeS002G016082F00LogDown q11EdgeS002G016082F00LogUp q11EdgeS002G016082F00LogY q11EdgeS002G016082F00LogH0 q11EdgeS002G016082F00LogP6 q11EdgeS002G016082F00LogPositive
    q11EdgeS002G016082F00LogDown_exact q11EdgeS002G016082F00LogUp_exact q11EdgeS002G016082F00LogY_exact q11EdgeS002G016082F00LogH0_exact q11EdgeS002G016082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F00LogDown = N3.frac (288436699993) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G016082F00LogUp = N3.frac (1153746799973) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082F00LogY = N3.frac (13558793049) (563314606937) := rfl
  have hBridge7 : q11EdgeS002G016082F00LogH0 = N3.frac (1238952760656572330513486949851581661231845005333384554400334948370003924416633628058042496272797800189205767051011793228) (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865) := rfl
  have hBridge8 : q11EdgeS002G016082F00LogP6 = N3.frac (38605784719843365306488880333302907879043470874277854490450411995827275754448746666933736694764134180711880117694978698401) (1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (288436699993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288436699992 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (563314606937 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563314606936 rfl
  have hInt15 : (0 : Int) * 563314606937 ≤ (13558793049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13558793049 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G016082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13558793049 : Int) * (1238952760656572330513486949851581661231845005333384554400334948370003924416633628058042496272797800189205767051011793228 : Int) * (697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 : Int) = (16798704079229693591131997456399837009966212835759662423847223861230983090482973416093037967010219220987894039121971930436831672172 : Int) * 563314606937 * 1238713461789692820656530307434559849313951795748601064261457475403264657617336151718217484862668222926941708453054626865 := rfl
  have hBridge21 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0) = N3.frac (16798704079229693591131997456399837009966212835759662423847223861230983090482973416093037967010219220987894039121971930436831672172) (697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (16798704079229693591131997456399837009966212835759662423847223861230983090482973416093037967010219220987894039121971930436831672172 : Int) * (697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 : Int) = (33597408158459387182263994912799674019932425671519324847694447722461966180965946832186075934020438441975788078243943860873663344344 : Int) * 1 * 697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) = N3.frac (33597408158459387182263994912799674019932425671519324847694447722461966180965946832186075934020438441975788078243943860873663344344) (697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (575126218212304150578550242654592725712976008335423781447814980768233764702807457515699392836804545314620740795956394950077671172820823943235465534351097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13558793049 : Int) * (38605784719843365306488880333302907879043470874277854490450411995827275754448746666933736694764134180711880117694978698401 : Int) * (575126218212304150578550242654592725712976008335423781447814980768233764702807457515699392836804545314620740795956394950077671172820823943235465534351097 : Int) = (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649 : Int) * 563314606937 * 1020968054316093986890817769667233651553459057352815461540201734632573577103530696964905486190585487417739953090323489507468161591256798571681 := rfl
  have hBridge31 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) = N3.frac (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649) (575126218212304150578550242654592725712976008335423781447814980768233764702807457515699392836804545314620740795956394950077671172820823943235465534351097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (563314606937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13558793049 : Int) * (13558793049 : Int) * (317323346388586808521969 : Int) = (183840868945610716401 : Int) * 563314606937 * 563314606937 := rfl
  have hBridge36 : (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) = N3.frac (183840868945610716401) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G016082F00LogY ^ 2) = (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogY) := pow_two q11EdgeS002G016082F00LogY
  have hBridge38 : (q11EdgeS002G016082F00LogY ^ 2) = N3.frac (183840868945610716401) (317323346388586808521969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 317323346388586808521969 - (183840868945610716401 : Int) * 1) * (317323346388586808521969 : Int) = (317139505519641197805568 : Int) * 1 * 317323346388586808521969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2)) = N3.frac (317139505519641197805568) (317323346388586808521969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (575126218212304150578550242654592725712976008335423781447814980768233764702807457515699392836804545314620740795956394950077671172820823943235465534351097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (317323346388586808521969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (574793019584113471135082556967557475448841827897301433290654381499604369181806524692785846710942639929099084713565846297927226699846640818991184566288384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (317139505519641197805568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649 : Int) * 317323346388586808521969 * (574793019584113471135082556967557475448841827897301433290654381499604369181806524692785846710942639929099084713565846297927226699846640818991184566288384 : Int) = (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649 : Int) * 575126218212304150578550242654592725712976008335423781447814980768233764702807457515699392836804545314620740795956394950077671172820823943235465534351097 * (317139505519641197805568 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))) = N3.frac (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649) (574793019584113471135082556967557475448841827897301433290654381499604369181806524692785846710942639929099084713565846297927226699846640818991184566288384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (574793019584113471135082556967557475448841827897301433290654381499604369181806524692785846710942639929099084713565846297927226699846640818991184566288384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (287396509792056735567541278483778737724420913948650716645327190749802184590903262346392923355471319964549542356782923148963613349923320409495592283144192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649 : Int) * (287396509792056735567541278483778737724420913948650716645327190749802184590903262346392923355471319964549542356782923148963613349923320409495592283144192 : Int) = (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649 : Int) * 1 * 574793019584113471135082556967557475448841827897301433290654381499604369181806524692785846710942639929099084713565846297927226699846640818991184566288384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2)))) = N3.frac (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649) (287396509792056735567541278483778737724420913948650716645327190749802184590903262346392923355471319964549542356782923148963613349923320409495592283144192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G016082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G016082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G016082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G016082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1153746799973 : Int) * 274877906944 - (288436699993 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G016082F00LogUp - q11EdgeS002G016082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1153746799972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (288436699993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1153746799972 : Int) = (1 : Int) * 1099511627776 * (288436699993 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G016082F00LogUp - q11EdgeS002G016082F00LogDown) / q11EdgeS002G016082F00LogDown) = N3.frac (1) (1153746799972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (287396509792056735567541278483778737724420913948650716645327190749802184590903262346392923355471319964549542356782923148963613349923320409495592283144192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((33597408158459387182263994912799674019932425671519324847694447722461966180965946832186075934020438441975788078243943860873663344344 : Int) * 287396509792056735567541278483778737724420913948650716645327190749802184590903262346392923355471319964549542356782923148963613349923320409495592283144192 - (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649 : Int) * 697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505) * (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 : Int) = (5327532705057684515903945905798286927440692510553605903875069449817403037161426072203796797946730524687722081907020662822696651766518249988045506079613831 : Int) * 697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 * 287396509792056735567541278483778737724420913948650716645327190749802184590903262346392923355471319964549542356782923148963613349923320409495592283144192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))))) = N3.frac (5327532705057684515903945905798286927440692510553605903875069449817403037161426072203796797946730524687722081907020662822696651766518249988045506079613831) (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G016082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5327532705057684515903945905798286927440692510553605903875069449817403037161426072203796797946730524687722081907020662822696651766518249988045506079613831 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920) * (10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 : Int) = (22450720371464358808103227062409960509302797861798718133782052646370255305955293630545554197775161503470447133067072905025548458335910089204857401396598189028828709873367 : Int) * 110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))))) + ((q11EdgeS002G016082F00LogK : Rat) * L2.lo)) = N3.frac (22450720371464358808103227062409960509302797861798718133782052646370255305955293630545554197775161503470447133067072905025548458335910089204857401396598189028828709873367) (10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (287396509792056735567541278483778737724420913948650716645327190749802184590903262346392923355471319964549542356782923148963613349923320409495592283144192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((33597408158459387182263994912799674019932425671519324847694447722461966180965946832186075934020438441975788078243943860873663344344 : Int) * 287396509792056735567541278483778737724420913948650716645327190749802184590903262346392923355471319964549542356782923148963613349923320409495592283144192 + (523447845510602633886389185258980270561861945658992526359752483048209083504025897134383067240564177223939550011523979078082546214649 : Int) * 697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505) * (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 : Int) = (5327532705057684516307000746841450955533212183203020712207703147974827282458435484150917792244830465481197043682255079285130105275391713878169066664893561 : Int) * 697785386835631379826104204414726850365890704932288516182062795955530376172293597262147879667694697423130460164743717449446675562505 * 287396509792056735567541278483778737724420913948650716645327190749802184590903262346392923355471319964549542356782923148963613349923320409495592283144192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))))) = N3.frac (5327532705057684516307000746841450955533212183203020712207703147974827282458435484150917792244830465481197043682255079285130105275391713878169066664893561) (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1153746799972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5327532705057684516307000746841450955533212183203020712207703147974827282458435484150917792244830465481197043682255079285130105275391713878169066664893561 : Int) * 1153746799972 + (1 : Int) * 110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920) * (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 : Int) = (5327532705153587409621744609365114050734791403782047470978729230260853730152749853302744309414466314501628790022893824896298266512730530032949270787660921 : Int) * 110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 * 1153746799972 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))))) + ((q11EdgeS002G016082F00LogUp - q11EdgeS002G016082F00LogDown) / q11EdgeS002G016082F00LogDown)) = N3.frac (5327532705153587409621744609365114050734791403782047470978729230260853730152749853302744309414466314501628790022893824896298266512730530032949270787660921) (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G016082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5327532705153587409621744609365114050734791403782047470978729230260853730152749853302744309414466314501628790022893824896298266512730530032949270787660921 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920) * (10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 : Int) = (22450720371473504820795653903418781296053077199670003191724954823804617934006734507164413396790800718732287050687869350550971158852448380781429508533058352629079660599593 : Int) * 110647656269941843193503392216254814023902051870230525908450968438673841067497756003361275491856458186351573807361425412350991139720478357655803029010513920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))))) + ((q11EdgeS002G016082F00LogUp - q11EdgeS002G016082F00LogDown) / q11EdgeS002G016082F00LogDown)) + ((q11EdgeS002G016082F00LogK : Rat) * L2.hi)) = N3.frac (22450720371473504820795653903418781296053077199670003191724954823804617934006734507164413396790800718732287050687869350550971158852448380781429508533058352629079660599593) (10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2339310129355 : Int) * 10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 ≤ (22450720371464358808103227062409960509302797861798718133782052646370255305955293630545554197775161503470447133067072905025548458335910089204857401396598189028828709873367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9304052301986782474294911233194167464156993090709666087593485357528123681636904273825840651881153698142606114319948981867762945575652436692266027941199383547792999841792 rfl
  have hInt114 : (22450720371464358808103227062409960509302797861798718133782052646370255305955293630545554197775161503470447133067072905025548458335910089204857401396598189028828709873367 : Int) * 1099511627776 < ((2339310129355 : Int)+1) * 10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248130493532268428405836468093561229223558425845216525440855352031683243898083748345301496313775251819206268126476018547179904510605341251898537050800616452207000158207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))))) + ((q11EdgeS002G016082F00LogK : Rat) * L2.lo))) = N3.frac (2339310129355) 1099511627776 := root129_rdn_cert (2339310129355 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2339310129357 : Int)-1) * 10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 < (22450720371473504820795653903418781296053077199670003191724954823804617934006734507164413396790800718732287050687869350550971158852448380781429508533058352629079660599593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8808016809577923956996256745971046776332558401861634650949973213869314069528173301491708957371094628156438661085949016853593075480301522595682101640386778632111593095167 rfl
  have hInt118 : (22450720371473504820795653903418781296053077199670003191724954823804617934006734507164413396790800718732287050687869350550971158852448380781429508533058352629079660599593 : Int) * 1099511627776 ≤ (2339310129357 : Int) * 10552182795519050902700747701287728693380551516554882613034340709559806925534988022171142148194928949961812382446425000414942850086257777944164564992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1744165985941126945704490955316681917047993114693247962084367495690492856006814720679433190823834321805373721360475983561349774605956255348482463351613221367888406904832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))))) + ((q11EdgeS002G016082F00LogUp - q11EdgeS002G016082F00LogDown) / q11EdgeS002G016082F00LogDown)) + ((q11EdgeS002G016082F00LogK : Rat) * L2.hi))) = N3.frac (2339310129357) 1099511627776 := root129_rup_cert (2339310129357 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G016082F00LogPositive.lo = N3.frac (2339310129355) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G016082F00LogPositive.hi = N3.frac (2339310129357) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2339310129355 : Int) * 1099511627776 = (2339310129355 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))))) + ((q11EdgeS002G016082F00LogK : Rat) * L2.lo))) = q11EdgeS002G016082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2339310129357 : Int) * 1099511627776 = (2339310129357 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F00LogY * q11EdgeS002G016082F00LogP6) / ((1 : Rat) - (q11EdgeS002G016082F00LogY ^ 2))))) + ((q11EdgeS002G016082F00LogUp - q11EdgeS002G016082F00LogDown) / q11EdgeS002G016082F00LogDown)) + ((q11EdgeS002G016082F00LogK : Rat) * L2.hi))) = q11EdgeS002G016082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G016082F00LogValue : QI := ⟨((2339310129355 : Rat) / 1099511627776), ((2339310129357 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G016082F00LogValue_exact : logI q11EdgeS002G016082F00LogArgument = q11EdgeS002G016082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082F00LogArgument q11EdgeS002G016082F00LogK q11EdgeS002G016082F00LogPositive q11EdgeS002G016082F00LogValue q11EdgeS002G016082F00LogK_exact q11EdgeS002G016082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F00LogArgument = N3.frac (51801620759376401708731017402101801929081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (51801620759376401708731017402101801929081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51801620759376401708731017402101801929080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F00LogPositive.lo = N3.frac (2339310129355) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G016082F00LogPositive.hi = N3.frac (2339310129357) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G016082F00LogValue.lo = N3.frac (2339310129355) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G016082F00LogValue.hi = N3.frac (2339310129357) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2339310129355 : Int) * 1099511627776 = (2339310129355 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G016082F00LogPositive.lo = q11EdgeS002G016082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2339310129357 : Int) * 1099511627776 = (2339310129357 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G016082F00LogPositive.hi = q11EdgeS002G016082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082F00AtanMagnitude : Rat := ((227212756209024090741 : Rat) / 13265902731250000000)
def q11EdgeS002G016082F00AtanReduced : Rat := ((13265902731250000000 : Rat) / 227212756209024090741)
def q11EdgeS002G016082F00AtanRatio : Rat := ((13265902731250000000 : Rat) / 227212756209024090741)
def q11EdgeS002G016082F00AtanDown : Rat := ((64195402359 : Rat) / 1099511627776)
def q11EdgeS002G016082F00AtanUp : Rat := ((8024425295 : Rat) / 137438953472)
def q11EdgeS002G016082F00AtanIndex : Nat := 0
theorem q11EdgeS002G016082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082F00AtanArgument = q11EdgeS002G016082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082F00AtanArgument = N3.frac (227212756209024090741) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (227212756209024090741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227212756209024090741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082F00AtanMagnitude = N3.frac (227212756209024090741) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227212756209024090741 : Int) * 13265902731250000000 = (227212756209024090741 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082F00AtanArgument = q11EdgeS002G016082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082F00AtanMagnitude = q11EdgeS002G016082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G016082F00AtanMagnitude = N3.frac (227212756209024090741) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (227212756209024090741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213946853477774090740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (227212756209024090741 : Int) = (13265902731250000000 : Int) * 1 * (227212756209024090741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082F00AtanMagnitude) = N3.frac (13265902731250000000) (227212756209024090741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082F00AtanReduced = N3.frac (13265902731250000000) (227212756209024090741) := rfl
  have hInt14 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 227212756209024090741 = (13265902731250000000 : Int) * 227212756209024090741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082F00AtanMagnitude) = q11EdgeS002G016082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082F00AtanIndex_exact : atIdx q11EdgeS002G016082F00AtanReduced = q11EdgeS002G016082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G016082F00AtanReduced = N3.frac (13265902731250000000) (227212756209024090741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (227212756209024090741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227212756209024090740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 227212756209024090741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121085534359024090740 rfl
  have hBridge13 : q11EdgeS002G016082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082F00AtanIndex]
theorem q11EdgeS002G016082F00AtanRatio_exact : (q11EdgeS002G016082F00AtanReduced - (q11EdgeS002G016082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082F00AtanReduced * ((q11EdgeS002G016082F00AtanIndex : Rat) / 4)) = q11EdgeS002G016082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G016082F00AtanReduced = N3.frac (13265902731250000000) (227212756209024090741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 227212756209024090741) * (227212756209024090741 : Int) = (13265902731250000000 : Int) * 227212756209024090741 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082F00AtanReduced - ((q11EdgeS002G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (227212756209024090741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227212756209024090741 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082F00AtanReduced * ((q11EdgeS002G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082F00AtanReduced * ((q11EdgeS002G016082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (227212756209024090741 : Int) = (13265902731250000000 : Int) * 227212756209024090741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F00AtanReduced - ((q11EdgeS002G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F00AtanReduced * ((q11EdgeS002G016082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (227212756209024090741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082F00AtanRatio = N3.frac (13265902731250000000) (227212756209024090741) := rfl
  have hInt35 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (227212756209024090741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 227212756209024090741 = (13265902731250000000 : Int) * 227212756209024090741 := rfl
  have hBridge38 : ((q11EdgeS002G016082F00AtanReduced - ((q11EdgeS002G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F00AtanReduced * ((q11EdgeS002G016082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082F00AtanDown_exact : rdn q11EdgeS002G016082F00AtanRatio = q11EdgeS002G016082F00AtanDown := by
  have hBridge1 : q11EdgeS002G016082F00AtanRatio = N3.frac (13265902731250000000) (227212756209024090741) := rfl
  have hInt2 : 0 < (227212756209024090741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64195402359 : Int) * 227212756209024090741 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19094751357378541981 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((64195402359 : Int)+1) * 227212756209024090741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208118004851645548759 rfl
  have hBridge5 : (rdn q11EdgeS002G016082F00AtanRatio) = N3.frac (64195402359) 1099511627776 := root129_rdn_cert (64195402359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64195402359 : Int) * 1099511627776 = (64195402359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082F00AtanRatio) = q11EdgeS002G016082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082F00AtanUp_exact : rup q11EdgeS002G016082F00AtanRatio = q11EdgeS002G016082F00AtanUp := by
  have hBridge1 : q11EdgeS002G016082F00AtanRatio = N3.frac (13265902731250000000) (227212756209024090741) := rfl
  have hInt2 : 0 < (227212756209024090741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64195402360 : Int)-1) * 227212756209024090741 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19094751357378541980 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (64195402360 : Int) * 227212756209024090741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208118004851645548760 rfl
  have hBridge5 : (rup q11EdgeS002G016082F00AtanRatio) = N3.frac (64195402360) 1099511627776 := root129_rup_cert (64195402360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F00AtanUp = N3.frac (8024425295) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64195402360 : Int) * 137438953472 = (8024425295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082F00AtanRatio) = q11EdgeS002G016082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082F00AtanH0 : Rat := ((90276259333299336006764082544062627542755299843565367443220317898335360564118510239396113140727665516276101289532474144167 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G016082F00AtanH1 : Rat := ((74607011028907680023466127461100860552310544874186662524622984287281946902956688721158307076124059 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G016082F00AtanH2 : Rat := ((12337894470199095853591186227940189265104249894748257123662916186760155207 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G016082F00AtanH3 : Rat := ((1457637522107940874848599979428209098498435057045 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G016082F00AtanH4 : Rat := ((1205554051691328708807637 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G016082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F00AtanP1 : Rat := ((4121049684033902764881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G016082F00AtanP2 : Rat := ((16983050498275929813000292092674576366944161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G016082F00AtanP3 : Rat := ((69987994889851835468676231564736068851831372359709911070838809841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G016082F00AtanP4 : Rat := ((288424004226990307900251452258987228804294277557372729993519186182589207349489291993921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G016082F00AtanP5 : Rat := ((1188609651487431443844738153415448427210687870708152920465170926918747796872334110165509759632861059344288401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G016082F00AtanP6 : Rat := ((4898319428701926635177687652362751773959156306145371642637566816816816885061231813388294673144535654003028675522205281689358445281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G016082F00AtanH6_exact : hsum (-q11EdgeS002G016082F00AtanDown ^ 2) 6 0 = q11EdgeS002G016082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge8 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (-4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082F00AtanH5_exact : hsum (-q11EdgeS002G016082F00AtanDown ^ 2) 5 1 = q11EdgeS002G016082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge8 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (-4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4121049684033902764881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH6)) = q11EdgeS002G016082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F00AtanDown ^ 2) 5 0 q11EdgeS002G016082F00AtanH6 q11EdgeS002G016082F00AtanH5 q11EdgeS002G016082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_86007cb6644bf759 : q11EdgeS002G016082F00AtanH4 = N3.frac (1205554051691328708807637) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanH4_exact : hsum (-q11EdgeS002G016082F00AtanDown ^ 2) 4 2 = q11EdgeS002G016082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge8 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (-4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F00AtanH4 = N3.frac (1205554051691328708807637) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_86007cb6644bf759
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4121049684033902764881 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-374640880366718433171 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH5) = N3.frac (-374640880366718433171) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-374640880366718433171 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1205554051691328708807637 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH5)) = N3.frac (1205554051691328708807637) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1205554051691328708807637 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1205554051691328708807637 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH5)) = q11EdgeS002G016082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F00AtanDown ^ 2) 4 1 q11EdgeS002G016082F00AtanH5 q11EdgeS002G016082F00AtanH4 q11EdgeS002G016082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1c0a3dcb0c44443c : q11EdgeS002G016082F00AtanH3 = N3.frac (1457637522107940874848599979428209098498435057045) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanH3_exact : hsum (-q11EdgeS002G016082F00AtanDown ^ 2) 3 3 = q11EdgeS002G016082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge8 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (-4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F00AtanH3 = N3.frac (1457637522107940874848599979428209098498435057045) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c0a3dcb0c44443c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F00AtanH4 = N3.frac (1205554051691328708807637) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_86007cb6644bf759
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4121049684033902764881 : Int) * (1205554051691328708807637 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-552016460423149050726407612581988736785355133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH4) = N3.frac (-552016460423149050726407612581988736785355133) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-552016460423149050726407612581988736785355133 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1457637522107940874848599979428209098498435057045 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH4)) = N3.frac (1457637522107940874848599979428209098498435057045) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1457637522107940874848599979428209098498435057045 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1457637522107940874848599979428209098498435057045 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH4)) = q11EdgeS002G016082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F00AtanDown ^ 2) 3 2 q11EdgeS002G016082F00AtanH4 q11EdgeS002G016082F00AtanH3 q11EdgeS002G016082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1f733a943a2c1d3c : q11EdgeS002G016082F00AtanH2 = N3.frac (12337894470199095853591186227940189265104249894748257123662916186760155207) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanH2_exact : hsum (-q11EdgeS002G016082F00AtanDown ^ 2) 2 4 = q11EdgeS002G016082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge8 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (-4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F00AtanH2 = N3.frac (12337894470199095853591186227940189265104249894748257123662916186760155207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f733a943a2c1d3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F00AtanH3 = N3.frac (1457637522107940874848599979428209098498435057045) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c0a3dcb0c44443c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-4121049684033902764881 : Int) * (1457637522107940874848599979428209098498435057045 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-6006996649918890698379255452048069137627476676215116637665444457636645 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH3) = N3.frac (-6006996649918890698379255452048069137627476676215116637665444457636645) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-6006996649918890698379255452048069137627476676215116637665444457636645 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12337894470199095853591186227940189265104249894748257123662916186760155207 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH3)) = N3.frac (12337894470199095853591186227940189265104249894748257123662916186760155207) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12337894470199095853591186227940189265104249894748257123662916186760155207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12337894470199095853591186227940189265104249894748257123662916186760155207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH3)) = q11EdgeS002G016082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F00AtanDown ^ 2) 2 3 q11EdgeS002G016082F00AtanH3 q11EdgeS002G016082F00AtanH2 q11EdgeS002G016082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7db86df82721ba82 : q11EdgeS002G016082F00AtanH1 = N3.frac (74607011028907680023466127461100860552310544874186662524622984287281946902956688721158307076124059) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanH1_exact : hsum (-q11EdgeS002G016082F00AtanDown ^ 2) 1 5 = q11EdgeS002G016082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge8 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (-4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F00AtanH1 = N3.frac (74607011028907680023466127461100860552310544874186662524622984287281946902956688721158307076124059) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7db86df82721ba82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F00AtanH2 = N3.frac (12337894470199095853591186227940189265104249894748257123662916186760155207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f733a943a2c1d3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4121049684033902764881 : Int) * (12337894470199095853591186227940189265104249894748257123662916186760155207 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-50845076108057620119877418277821152928037802765394807841157328831914499788576843215121988885367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH2) = N3.frac (-50845076108057620119877418277821152928037802765394807841157328831914499788576843215121988885367) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-50845076108057620119877418277821152928037802765394807841157328831914499788576843215121988885367 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74607011028907680023466127461100860552310544874186662524622984287281946902956688721158307076124059 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH2)) = N3.frac (74607011028907680023466127461100860552310544874186662524622984287281946902956688721158307076124059) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74607011028907680023466127461100860552310544874186662524622984287281946902956688721158307076124059 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74607011028907680023466127461100860552310544874186662524622984287281946902956688721158307076124059 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH2)) = q11EdgeS002G016082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F00AtanDown ^ 2) 1 4 q11EdgeS002G016082F00AtanH2 q11EdgeS002G016082F00AtanH1 q11EdgeS002G016082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_084a49ad4e433548 : q11EdgeS002G016082F00AtanH0 = N3.frac (90276259333299336006764082544062627542755299843565367443220317898335360564118510239396113140727665516276101289532474144167) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanH0_exact : hsum (-q11EdgeS002G016082F00AtanDown ^ 2) 0 6 = q11EdgeS002G016082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge8 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (-4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F00AtanH0 = N3.frac (90276259333299336006764082544062627542755299843565367443220317898335360564118510239396113140727665516276101289532474144167) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_084a49ad4e433548
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F00AtanH1 = N3.frac (74607011028907680023466127461100860552310544874186662524622984287281946902956688721158307076124059) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7db86df82721ba82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4121049684033902764881 : Int) * (74607011028907680023466127461100860552310544874186662524622984287281946902956688721158307076124059 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-102486399742464631193088476042788058784402905457455505852759580587306206470931572641474224077158583980509729513688123993 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH1) = N3.frac (-102486399742464631193088476042788058784402905457455505852759580587306206470931572641474224077158583980509729513688123993) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-102486399742464631193088476042788058784402905457455505852759580587306206470931572641474224077158583980509729513688123993 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90276259333299336006764082544062627542755299843565367443220317898335360564118510239396113140727665516276101289532474144167 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH1)) = N3.frac (90276259333299336006764082544062627542755299843565367443220317898335360564118510239396113140727665516276101289532474144167) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90276259333299336006764082544062627542755299843565367443220317898335360564118510239396113140727665516276101289532474144167 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90276259333299336006764082544062627542755299843565367443220317898335360564118510239396113140727665516276101289532474144167 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F00AtanDown ^ 2)) * q11EdgeS002G016082F00AtanH1)) = q11EdgeS002G016082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F00AtanDown ^ 2) 0 5 q11EdgeS002G016082F00AtanH1 q11EdgeS002G016082F00AtanH0 q11EdgeS002G016082F00AtanH1_exact hBridge33
theorem q11EdgeS002G016082F00AtanP0_exact : (q11EdgeS002G016082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d20744d3218e3632 : q11EdgeS002G016082F00AtanP1 = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanP1_exact : (q11EdgeS002G016082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G016082F00AtanP1 = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d20744d3218e3632
  have hBridge2 : q11EdgeS002G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge10 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4121049684033902764881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F00AtanP0 * (q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4121049684033902764881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4121049684033902764881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F00AtanP0 * (q11EdgeS002G016082F00AtanDown ^ 2)) = q11EdgeS002G016082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00AtanDown ^ 2) 0 q11EdgeS002G016082F00AtanP0 q11EdgeS002G016082F00AtanP1 q11EdgeS002G016082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_70b4f0502219cbbc : q11EdgeS002G016082F00AtanP2 = N3.frac (16983050498275929813000292092674576366944161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanP2_exact : (q11EdgeS002G016082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G016082F00AtanP2 = N3.frac (16983050498275929813000292092674576366944161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70b4f0502219cbbc
  have hBridge2 : q11EdgeS002G016082F00AtanP1 = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d20744d3218e3632
  have hBridge3 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge10 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4121049684033902764881 : Int) * (4121049684033902764881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16983050498275929813000292092674576366944161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F00AtanP1 * (q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (16983050498275929813000292092674576366944161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16983050498275929813000292092674576366944161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16983050498275929813000292092674576366944161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F00AtanP1 * (q11EdgeS002G016082F00AtanDown ^ 2)) = q11EdgeS002G016082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00AtanDown ^ 2) 1 q11EdgeS002G016082F00AtanP1 q11EdgeS002G016082F00AtanP2 q11EdgeS002G016082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b90ff1770b56b577 : q11EdgeS002G016082F00AtanP3 = N3.frac (69987994889851835468676231564736068851831372359709911070838809841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanP3_exact : (q11EdgeS002G016082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G016082F00AtanP3 = N3.frac (69987994889851835468676231564736068851831372359709911070838809841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b90ff1770b56b577
  have hBridge2 : q11EdgeS002G016082F00AtanP2 = N3.frac (16983050498275929813000292092674576366944161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70b4f0502219cbbc
  have hBridge3 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge10 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16983050498275929813000292092674576366944161 : Int) * (4121049684033902764881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (69987994889851835468676231564736068851831372359709911070838809841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F00AtanP2 * (q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (69987994889851835468676231564736068851831372359709911070838809841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69987994889851835468676231564736068851831372359709911070838809841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (69987994889851835468676231564736068851831372359709911070838809841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F00AtanP2 * (q11EdgeS002G016082F00AtanDown ^ 2)) = q11EdgeS002G016082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00AtanDown ^ 2) 2 q11EdgeS002G016082F00AtanP2 q11EdgeS002G016082F00AtanP3 q11EdgeS002G016082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68c3b1f538caeb73 : q11EdgeS002G016082F00AtanP4 = N3.frac (288424004226990307900251452258987228804294277557372729993519186182589207349489291993921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanP4_exact : (q11EdgeS002G016082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G016082F00AtanP4 = N3.frac (288424004226990307900251452258987228804294277557372729993519186182589207349489291993921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68c3b1f538caeb73
  have hBridge2 : q11EdgeS002G016082F00AtanP3 = N3.frac (69987994889851835468676231564736068851831372359709911070838809841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b90ff1770b56b577
  have hBridge3 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge10 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69987994889851835468676231564736068851831372359709911070838809841 : Int) * (4121049684033902764881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (288424004226990307900251452258987228804294277557372729993519186182589207349489291993921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F00AtanP3 * (q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (288424004226990307900251452258987228804294277557372729993519186182589207349489291993921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288424004226990307900251452258987228804294277557372729993519186182589207349489291993921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (288424004226990307900251452258987228804294277557372729993519186182589207349489291993921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F00AtanP3 * (q11EdgeS002G016082F00AtanDown ^ 2)) = q11EdgeS002G016082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00AtanDown ^ 2) 3 q11EdgeS002G016082F00AtanP3 q11EdgeS002G016082F00AtanP4 q11EdgeS002G016082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d0180f7e7c90e16a : q11EdgeS002G016082F00AtanP5 = N3.frac (1188609651487431443844738153415448427210687870708152920465170926918747796872334110165509759632861059344288401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanP5_exact : (q11EdgeS002G016082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G016082F00AtanP5 = N3.frac (1188609651487431443844738153415448427210687870708152920465170926918747796872334110165509759632861059344288401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0180f7e7c90e16a
  have hBridge2 : q11EdgeS002G016082F00AtanP4 = N3.frac (288424004226990307900251452258987228804294277557372729993519186182589207349489291993921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_68c3b1f538caeb73
  have hBridge3 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge10 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288424004226990307900251452258987228804294277557372729993519186182589207349489291993921 : Int) * (4121049684033902764881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1188609651487431443844738153415448427210687870708152920465170926918747796872334110165509759632861059344288401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F00AtanP4 * (q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (1188609651487431443844738153415448427210687870708152920465170926918747796872334110165509759632861059344288401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1188609651487431443844738153415448427210687870708152920465170926918747796872334110165509759632861059344288401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1188609651487431443844738153415448427210687870708152920465170926918747796872334110165509759632861059344288401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F00AtanP4 * (q11EdgeS002G016082F00AtanDown ^ 2)) = q11EdgeS002G016082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00AtanDown ^ 2) 4 q11EdgeS002G016082F00AtanP4 q11EdgeS002G016082F00AtanP5 q11EdgeS002G016082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_caf40cabd77ede6f : q11EdgeS002G016082F00AtanP6 = N3.frac (4898319428701926635177687652362751773959156306145371642637566816816816885061231813388294673144535654003028675522205281689358445281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanP6_exact : (q11EdgeS002G016082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G016082F00AtanP6 = N3.frac (4898319428701926635177687652362751773959156306145371642637566816816816885061231813388294673144535654003028675522205281689358445281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_caf40cabd77ede6f
  have hBridge2 : q11EdgeS002G016082F00AtanP5 = N3.frac (1188609651487431443844738153415448427210687870708152920465170926918747796872334110165509759632861059344288401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0180f7e7c90e16a
  have hBridge3 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64195402359 : Int) * (64195402359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4121049684033902764881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F00AtanDown ^ 2) = (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanDown) := pow_two q11EdgeS002G016082F00AtanDown
  have hBridge10 : (q11EdgeS002G016082F00AtanDown ^ 2) = N3.frac (4121049684033902764881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1188609651487431443844738153415448427210687870708152920465170926918747796872334110165509759632861059344288401 : Int) * (4121049684033902764881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4898319428701926635177687652362751773959156306145371642637566816816816885061231813388294673144535654003028675522205281689358445281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F00AtanP5 * (q11EdgeS002G016082F00AtanDown ^ 2)) = N3.frac (4898319428701926635177687652362751773959156306145371642637566816816816885061231813388294673144535654003028675522205281689358445281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4898319428701926635177687652362751773959156306145371642637566816816816885061231813388294673144535654003028675522205281689358445281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4898319428701926635177687652362751773959156306145371642637566816816816885061231813388294673144535654003028675522205281689358445281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F00AtanP5 * (q11EdgeS002G016082F00AtanDown ^ 2)) = q11EdgeS002G016082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F00AtanDown ^ 2) 5 q11EdgeS002G016082F00AtanP5 q11EdgeS002G016082F00AtanP6 q11EdgeS002G016082F00AtanP5_exact hBridge19
def q11EdgeS002G016082F00AtanSeries : QI := ⟨((91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Rat) / (455 * 2 ^ 520)), ((91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G016082F00AtanShifted : QI := ⟨((91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Rat) / (455 * 2 ^ 520)), ((91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G016082F00AtanPositive : QI := ⟨((45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743 : Rat) / (8678436279296875 * 2 ^ 520)), ((45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G016082F00AtanValue : QI := ⟨((415746554801 : Rat) / 274877906944), ((831493109603 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_aa981253aea9ac9f : q11EdgeS002G016082F00AtanSeries.lo = N3.frac (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_867f20039f7cc5a8 : q11EdgeS002G016082F00AtanSeries.hi = N3.frac (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanSeries_exact : atser q11EdgeS002G016082F00AtanRatio = q11EdgeS002G016082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082F00AtanRatio q11EdgeS002G016082F00AtanDown q11EdgeS002G016082F00AtanUp q11EdgeS002G016082F00AtanH0 q11EdgeS002G016082F00AtanP6 q11EdgeS002G016082F00AtanSeries
    q11EdgeS002G016082F00AtanDown_exact q11EdgeS002G016082F00AtanUp_exact q11EdgeS002G016082F00AtanH0_exact q11EdgeS002G016082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F00AtanDown = N3.frac (64195402359) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082F00AtanUp = N3.frac (8024425295) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G016082F00AtanH0 = N3.frac (90276259333299336006764082544062627542755299843565367443220317898335360564118510239396113140727665516276101289532474144167) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_084a49ad4e433548
  have hBridge7 : q11EdgeS002G016082F00AtanP6 = N3.frac (4898319428701926635177687652362751773959156306145371642637566816816816885061231813388294673144535654003028675522205281689358445281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_caf40cabd77ede6f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (64195402359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64195402359 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (64195402359 : Int) * (90276259333299336006764082544062627542755299843565367443220317898335360564118510239396113140727665516276101289532474144167 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (5795320791366579961941756624505588721601931948937368520135207394167527727730928982977694896249699677860113785617375932681564737889953 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanH0) = N3.frac (5795320791366579961941756624505588721601931948937368520135207394167527727730928982977694896249699677860113785617375932681564737889953) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64195402359 : Int) * (4898319428701926635177687652362751773959156306145371642637566816816816885061231813388294673144535654003028675522205281689358445281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (314449586608427193423730662302652967153749057505174316944707361814302407534130832612632779643369858070945634829762822497043300643388479817879 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanP6) = N3.frac (314449586608427193423730662302652967153749057505174316944707361814302407534130832612632779643369858070945634829762822497043300643388479817879) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (314449586608427193423730662302652967153749057505174316944707361814302407534130832612632779643369858070945634829762822497043300643388479817879 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (314449586608427193423730662302652967153749057505174316944707361814302407534130832612632779643369858070945634829762822497043300643388479817879 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanP6) / (13 : Rat)) = N3.frac (314449586608427193423730662302652967153749057505174316944707361814302407534130832612632779643369858070945634829762822497043300643388479817879) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((5795320791366579961941756624505588721601931948937368520135207394167527727730928982977694896249699677860113785617375932681564737889953 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (314449586608427193423730662302652967153749057505174316944707361814302407534130832612632779643369858070945634829762822497043300643388479817879 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanH0) - ((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanP6) / (13 : Rat))) = N3.frac (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((5795320791366579961941756624505588721601931948937368520135207394167527727730928982977694896249699677860113785617375932681564737889953 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (314449586608427193423730662302652967153749057505174316944707361814302407534130832612632779643369858070945634829762822497043300643388479817879 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (91079468189223083589105471512384886588620343091735727965429730881658239257559296443600248754268031532301181115652153206783902071023415792354258201825760472229 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanH0) + ((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanP6) / (13 : Rat))) = N3.frac (91079468189223083589105471512384886588620343091735727965429730881658239257559296443600248754268031532301181115652153206783902071023415792354258201825760472229) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8024425295 : Int) * 1099511627776 - (64195402359 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G016082F00AtanUp - q11EdgeS002G016082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((91079468189223083589105471512384886588620343091735727965429730881658239257559296443600248754268031532301181115652153206783902071023415792354258201825760472229 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanH0) + ((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F00AtanUp - q11EdgeS002G016082F00AtanDown)) = N3.frac (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082F00AtanSeries.lo = N3.frac (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa981253aea9ac9f
  have hBridge52 : q11EdgeS002G016082F00AtanSeries.hi = N3.frac (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_867f20039f7cc5a8
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanH0) - ((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanP6) / (13 : Rat))) = q11EdgeS002G016082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanH0) + ((q11EdgeS002G016082F00AtanDown * q11EdgeS002G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F00AtanUp - q11EdgeS002G016082F00AtanDown)) = q11EdgeS002G016082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0ede0eb402463728 : q11EdgeS002G016082F00AtanShifted.lo = N3.frac (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d01e60bf6f4dce7 : q11EdgeS002G016082F00AtanShifted.hi = N3.frac (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanShifted_exact : atanS q11EdgeS002G016082F00AtanReduced = q11EdgeS002G016082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082F00AtanReduced q11EdgeS002G016082F00AtanRatio q11EdgeS002G016082F00AtanIndex q11EdgeS002G016082F00AtanSeries q11EdgeS002G016082F00AtanShifted
    q11EdgeS002G016082F00AtanIndex_exact q11EdgeS002G016082F00AtanRatio_exact q11EdgeS002G016082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F00AtanSeries.lo = N3.frac (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa981253aea9ac9f
  have hBridge5 : q11EdgeS002G016082F00AtanSeries.hi = N3.frac (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_867f20039f7cc5a8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082F00AtanSeries.lo) = N3.frac (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082F00AtanSeries.hi) = N3.frac (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082F00AtanShifted.lo = N3.frac (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ede0eb402463728
  have hBridge17 : q11EdgeS002G016082F00AtanShifted.hi = N3.frac (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d01e60bf6f4dce7
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082F00AtanSeries.lo) = q11EdgeS002G016082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082F00AtanSeries.hi) = q11EdgeS002G016082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_591df0af26310bd5 : q11EdgeS002G016082F00AtanPositive.lo = N3.frac (45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdaaff18bd763377 : q11EdgeS002G016082F00AtanPositive.hi = N3.frac (45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F00AtanPositive_exact : atanP q11EdgeS002G016082F00AtanMagnitude = q11EdgeS002G016082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082F00AtanMagnitude q11EdgeS002G016082F00AtanReduced q11EdgeS002G016082F00AtanShifted q11EdgeS002G016082F00AtanPositive
    q11EdgeS002G016082F00AtanReduced_exact q11EdgeS002G016082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F00AtanMagnitude = N3.frac (227212756209024090741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (227212756209024090741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213946853477774090740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082F00AtanShifted.lo = N3.frac (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ede0eb402463728
  have hBridge24 : q11EdgeS002G016082F00AtanShifted.hi = N3.frac (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d01e60bf6f4dce7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (91079468190643479179499247977663513328176233760851340120342292755299155674188840584763242111422770809195069962529874460444142084440844621288334371640122502309 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F00AtanShifted.hi) = N3.frac (45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (91079468189223061577634408922481346927473981906028027202995705519456053128043969442431721365109748648006606079762088240589463987625840999323213164632173220699 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F00AtanShifted.lo) = N3.frac (45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082F00AtanPositive.lo = N3.frac (45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_591df0af26310bd5
  have hBridge46 : q11EdgeS002G016082F00AtanPositive.hi = N3.frac (45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdaaff18bd763377
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F00AtanShifted.hi) = q11EdgeS002G016082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F00AtanShifted.lo) = q11EdgeS002G016082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082F00AtanValue_exact : atanI q11EdgeS002G016082F00AtanArgument = q11EdgeS002G016082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082F00AtanArgument q11EdgeS002G016082F00AtanMagnitude q11EdgeS002G016082F00AtanPositive q11EdgeS002G016082F00AtanValue
    q11EdgeS002G016082F00AtanMagnitude_exact q11EdgeS002G016082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F00AtanArgument = N3.frac (227212756209024090741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (227212756209024090741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227212756209024090741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F00AtanPositive.lo = N3.frac (45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_591df0af26310bd5
  have hBridge10 : q11EdgeS002G016082F00AtanPositive.hi = N3.frac (45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdaaff18bd763377
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1662986219204 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19751578869187636858225581957409416879595144814790439027745001265835346141175819790005638154806215219100023569252514015365130273057615422065139827362940182627401502522605568 rfl
  have hInt13 : (45053449490431243405132665531955524927051220957571194494945546434760054316456935763689610439478309031132905067806974178209985874048752601551951272611928093837660477750093743 : Int) * 1099511627776 < ((1662986219204 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10036275662667254158894444283721735405576297804201450556552950183839471406106718659432119685359512610973045256308282630818746761509941654720149773700381417372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G016082F00AtanPositive.lo) = N3.frac (1662986219204) 1099511627776 := root129_rdn_cert (1662986219204 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1662986219206 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19752040646953717505011810366237155092657645171047825697865157169556119495792503238728509308060662449950866009355617317159198579088817924891191253249275735210893466849509375 rfl
  have hInt17 : (45053449490458335720991001911837969975411934229928723137637932487649994815749902097596834639105762948073172162877244540608922196280480451473794753072240497782568676243691601 : Int) * 1099511627776 ≤ (1662986219206 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10035813884901173512108215874893997192513797447944063886432794280118698051490035210709248532105065380122202816205179329024678455478739151894098347814045864789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G016082F00AtanPositive.hi) = N3.frac (1662986219206) 1099511627776 := root129_rup_cert (1662986219206 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082F00AtanValue.lo = N3.frac (415746554801) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G016082F00AtanValue.hi = N3.frac (831493109603) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662986219204 : Int) * 274877906944 = (415746554801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082F00AtanPositive.lo) = q11EdgeS002G016082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662986219206 : Int) * 549755813888 = (831493109603 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082F00AtanPositive.hi) = q11EdgeS002G016082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082F00 : EV := ⟨⟨((241860577029 : Rat) / 549755813888), ((241860577031 : Rat) / 549755813888)⟩, ⟨((2339310129355 : Rat) / 2199023255552), ((2339310129357 : Rat) / 2199023255552)⟩, ⟨((415746554801 : Rat) / 274877906944), ((831493109603 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G016082F00AtU_exact : edge q11EdgeS002G016082F00U q11EdgeS002G016082Y = q11EdgeS002G016082F00 := by
  refine q11Edge082_exact q11EdgeS002G016082F00U q11EdgeS002G016082Y q11EdgeS002G016082F00LogArgument q11EdgeS002G016082F00AtanArgument q11EdgeS002G016082F00LogValue q11EdgeS002G016082F00AtanValue q11EdgeS002G016082F00
    q11EdgeS002G016082F00LogArgument_exact q11EdgeS002G016082F00AtanArgument_exact q11EdgeS002G016082F00LogValue_exact q11EdgeS002G016082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F00U = N3.frac (227212756209024090741) (78554548910875045000) := rfl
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
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (227212756209024090741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227212756209024090741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082F00LogValue.lo = N3.frac (2339310129355) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G016082F00LogValue.hi = N3.frac (2339310129357) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2339310129355 : Int) * (2199023255552 : Int) = (2339310129355 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.lo) = N3.frac (2339310129355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2339310129357 : Int) * (2199023255552 : Int) = (2339310129357 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.hi) = N3.frac (2339310129357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082F00AtanValue.lo = N3.frac (415746554801) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G016082F00AtanValue.hi = N3.frac (831493109603) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2339310129355 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (140286873803 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.lo) - (1 : Rat)) = N3.frac (140286873803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227212756209024090741 : Int) * (140286873803 : Int) * (172743279884411257352974499840000 : Int) = (31874967256727167307569487758023 : Int) * 78554548910875045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.lo) - (1 : Rat))) = N3.frac (31874967256727167307569487758023) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269911374819392589614022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (415746554801 : Int) * (269911374819392589614022656 : Int) = (68940666960529546252890625 : Int) * 15710909782175009 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082F00AtanValue.lo) = N3.frac (68940666960529546252890625) (269911374819392589614022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269911374819392589614022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31874967256727167307569487758023 : Int) * 269911374819392589614022656 + (68940666960529546252890625 : Int) * 172743279884411257352974499840000) * (172743279884411257352974499840000 : Int) = (75996994111466076909419487758023 : Int) * 172743279884411257352974499840000 * 269911374819392589614022656 := rfl
  have hBridge57 : ((q11EdgeS002G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F00AtanValue.lo)) = N3.frac (75996994111466076909419487758023) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2339310129357 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (140286873805 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.hi) - (1 : Rat)) = N3.frac (140286873805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34548655976882251470594899968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227212756209024090741 : Int) * (140286873805 : Int) * (34548655976882251470594899968000 : Int) = (6374993451436318563997507187901 : Int) * 78554548910875045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.hi) - (1 : Rat))) = N3.frac (6374993451436318563997507187901) (34548655976882251470594899968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (831493109603 : Int) * (539822749638785179228045312 : Int) = (137881333921224916289921875 : Int) * 15710909782175009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082F00AtanValue.hi) = N3.frac (137881333921224916289921875) (539822749638785179228045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34548655976882251470594899968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34548655976882251470594899968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6374993451436318563997507187901 : Int) * 539822749638785179228045312 + (137881333921224916289921875 : Int) * 34548655976882251470594899968000) * (34548655976882251470594899968000 : Int) = (15199398822394713206552507187901 : Int) * 34548655976882251470594899968000 * 539822749638785179228045312 := rfl
  have hBridge77 : ((q11EdgeS002G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F00AtanValue.hi)) = N3.frac (15199398822394713206552507187901) (34548655976882251470594899968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172743279884411257352974499840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (483721154058 : Int) * 172743279884411257352974499840000 ≤ (75996994111466076909419487758023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129642757812964970389837182926848 rfl
  have hInt80 : (75996994111466076909419487758023 : Int) * 1099511627776 < ((483721154058 : Int)+1) * 172743279884411257352974499840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43100522071446286963137316913151 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F00AtanValue.lo))) = N3.frac (483721154058) 1099511627776 := root129_rdn_cert (483721154058 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34548655976882251470594899968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((483721154062 : Int)-1) * 34548655976882251470594899968000 < (15199398822394713206552507187901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33880622049052268641156832690175 rfl
  have hInt84 : (15199398822394713206552507187901 : Int) * 1099511627776 ≤ (483721154062 : Int) * 34548655976882251470594899968000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 668033927829982829438067277824 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F00AtanValue.hi))) = N3.frac (483721154062) 1099511627776 := root129_rup_cert (483721154062 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082F00.g.lo = N3.frac (241860577029) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (483721154058 : Int) * 549755813888 = (241860577029 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F00AtanValue.lo))) = q11EdgeS002G016082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082F00.g.hi = N3.frac (241860577031) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (483721154062 : Int) * 549755813888 = (241860577031 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F00AtanValue.hi))) = q11EdgeS002G016082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082F00.l.lo = N3.frac (2339310129355) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2339310129355 : Int) * 2199023255552 = (2339310129355 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.lo) = q11EdgeS002G016082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082F00.l.hi = N3.frac (2339310129357) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2339310129357 : Int) * 2199023255552 = (2339310129357 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F00LogValue.hi) = q11EdgeS002G016082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082F00.a.lo = N3.frac (415746554801) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (415746554801 : Int) * 274877906944 = (415746554801 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G016082F00AtanValue.lo = q11EdgeS002G016082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082F00.a.hi = N3.frac (831493109603) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (831493109603 : Int) * 549755813888 = (831493109603 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G016082F00AtanValue.hi = q11EdgeS002G016082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082F00_exact : edge (q11EdgeS002G016082X + frequencyEdge 0) q11EdgeS002G016082Y = q11EdgeS002G016082F00 := by
  rw [q11EdgeS002G016082F00U_exact]
  exact q11EdgeS002G016082F00AtU_exact

end Li2Lean.P0.Q11Data
end
