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
def q11EdgeS002G016082F04U : Rat := ((541430951852524270741 : Rat) / 78554548910875045000)
def q11EdgeS002G016082F04LogArgument : Rat := ((293323459799205441252286404084473868689081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082F04AtanArgument : Rat := ((541430951852524270741 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082F04U_exact : q11EdgeS002G016082X + frequencyEdge 4 = q11EdgeS002G016082F04U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 2 + (9 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (541430951852524270741 : Int) * 78554548910875045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G016082X + frequencyEdge 4) = N3.frac (541430951852524270741) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082F04U = N3.frac (541430951852524270741) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (541430951852524270741 : Int) * 78554548910875045000 = (541430951852524270741 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X + frequencyEdge 4) = q11EdgeS002G016082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082F04LogArgument_exact : q11EdgeS002G016082F04U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082F04LogArgument := by
  have hBridge1 : q11EdgeS002G016082F04U = N3.frac (541430951852524270741) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (541430951852524270741 : Int) * (541430951852524270741 : Int) * (6170817154591059718602667603752025000000 : Int) = (293147475623930455042559841584473868689081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082F04U * q11EdgeS002G016082F04U) = N3.frac (293147475623930455042559841584473868689081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04U ^ 2) = (q11EdgeS002G016082F04U * q11EdgeS002G016082F04U) := pow_two q11EdgeS002G016082F04U
  have hBridge8 : (q11EdgeS002G016082F04U ^ 2) = N3.frac (293147475623930455042559841584473868689081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((293147475623930455042559841584473868689081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (293323459799205441252286404084473868689081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082F04U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (293323459799205441252286404084473868689081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082F04LogArgument = N3.frac (293323459799205441252286404084473868689081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (293323459799205441252286404084473868689081 : Int) * 6170817154591059718602667603752025000000 = (293323459799205441252286404084473868689081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082F04U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082F04AtanArgument_exact : q11EdgeS002G016082F04U / q11EdgeS002G016082Y = q11EdgeS002G016082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G016082F04U = N3.frac (541430951852524270741) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (541430951852524270741 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (541430951852524270741 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082F04U / q11EdgeS002G016082Y) = N3.frac (541430951852524270741) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082F04AtanArgument = N3.frac (541430951852524270741) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (541430951852524270741 : Int) * 13265902731250000000 = (541430951852524270741 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082F04U / q11EdgeS002G016082Y) = q11EdgeS002G016082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082F04LogK : Int := 6
def q11EdgeS002G016082F04LogDown : Rat := ((816627448473 : Rat) / 1099511627776)
def q11EdgeS002G016082F04LogUp : Rat := ((408313724237 : Rat) / 549755813888)
def q11EdgeS002G016082F04LogY : Rat := ((-282884179303 : Rat) / 1916139076249)
theorem q11EdgeS002G016082F04LogK_exact : logRed q11EdgeS002G016082F04LogArgument = q11EdgeS002G016082F04LogK := by
  have hBridge1 : q11EdgeS002G016082F04LogArgument = N3.frac (293323459799205441252286404084473868689081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2538641180976757309302948200119808405321 : Int) * 293323459799205441252286404084473868689081 + (-120671702910340213756808073434771713100295 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082F04LogArgument.num = (293323459799205441252286404084473868689081 : Int) ∧ q11EdgeS002G016082F04LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (2538641180976757309302948200119808405321) (-120671702910340213756808073434771713100295) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 293323459799205441252286404084473868689081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (293323459799205441252286404084473868689081 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 293323459799205441252286404084473868689081 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6170817154591059718602667603752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6170817154591059718602667603752025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6170817154591059718602667603752025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197466148946913910995285363320064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293323459799205441252286404084473868689081 : Int) * 1 * (197466148946913910995285363320064800000000 : Int) = (293323459799205441252286404084473868689081 : Int) * 6170817154591059718602667603752025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082F04LogArgument / pow2z (5 : Int)) = N3.frac (293323459799205441252286404084473868689081) (197466148946913910995285363320064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197466148946913910995285363320064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197466148946913910995285363320064799999999 rfl
  have hInt41 : (4 : Int) * 197466148946913910995285363320064800000000 < (293323459799205441252286404084473868689081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90105783609960679775717758973162406067242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G016082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G016082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 293323459799205441252286404084473868689081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G016082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G016082F04LogDown_exact : rdn (q11EdgeS002G016082F04LogArgument / pow2z q11EdgeS002G016082F04LogK) = q11EdgeS002G016082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F04LogArgument = N3.frac (293323459799205441252286404084473868689081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394932297893827821990570726640129600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293323459799205441252286404084473868689081 : Int) * 1 * (394932297893827821990570726640129600000000 : Int) = (293323459799205441252286404084473868689081 : Int) * 6170817154591059718602667603752025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F04LogArgument / pow2z q11EdgeS002G016082F04LogK) = N3.frac (293323459799205441252286404084473868689081) (394932297893827821990570726640129600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394932297893827821990570726640129600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816627448473 : Int) * 394932297893827821990570726640129600000000 ≤ (293323459799205441252286404084473868689081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97106695399151675498955032825428747513856 rfl
  have hInt18 : (293323459799205441252286404084473868689081 : Int) * 1099511627776 < ((816627448473 : Int)+1) * 394932297893827821990570726640129600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297825602494676146491615693814700852486143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082F04LogArgument / pow2z q11EdgeS002G016082F04LogK)) = N3.frac (816627448473) 1099511627776 := root129_rdn_cert (816627448473 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F04LogDown = N3.frac (816627448473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816627448473 : Int) * 1099511627776 = (816627448473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082F04LogArgument / pow2z q11EdgeS002G016082F04LogK)) = q11EdgeS002G016082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F04LogUp_exact : rup (q11EdgeS002G016082F04LogArgument / pow2z q11EdgeS002G016082F04LogK) = q11EdgeS002G016082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F04LogArgument = N3.frac (293323459799205441252286404084473868689081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394932297893827821990570726640129600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293323459799205441252286404084473868689081 : Int) * 1 * (394932297893827821990570726640129600000000 : Int) = (293323459799205441252286404084473868689081 : Int) * 6170817154591059718602667603752025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F04LogArgument / pow2z q11EdgeS002G016082F04LogK) = N3.frac (293323459799205441252286404084473868689081) (394932297893827821990570726640129600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394932297893827821990570726640129600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816627448474 : Int)-1) * 394932297893827821990570726640129600000000 < (293323459799205441252286404084473868689081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97106695399151675498955032825428747513855 rfl
  have hInt18 : (293323459799205441252286404084473868689081 : Int) * 1099511627776 ≤ (816627448474 : Int) * 394932297893827821990570726640129600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297825602494676146491615693814700852486144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082F04LogArgument / pow2z q11EdgeS002G016082F04LogK)) = N3.frac (816627448474) 1099511627776 := root129_rup_cert (816627448474 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F04LogUp = N3.frac (408313724237) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816627448474 : Int) * 549755813888 = (408313724237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082F04LogArgument / pow2z q11EdgeS002G016082F04LogK)) = q11EdgeS002G016082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F04LogY_exact : logCoordinate q11EdgeS002G016082F04LogDown = q11EdgeS002G016082F04LogY := by
  have hBridge1 : q11EdgeS002G016082F04LogDown = N3.frac (816627448473) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816627448473 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282884179303 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082F04LogDown - (1 : Rat)) = N3.frac (-282884179303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816627448473 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916139076249 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082F04LogDown + (1 : Rat)) = N3.frac (1916139076249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282884179303 : Int) * 1099511627776 * (1916139076249 : Int) = (-282884179303 : Int) * 1099511627776 * (1916139076249 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082F04LogDown - (1 : Rat)) / (q11EdgeS002G016082F04LogDown + (1 : Rat))) = N3.frac (-282884179303) (1916139076249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082F04LogDown = ((q11EdgeS002G016082F04LogDown - (1 : Rat)) / (q11EdgeS002G016082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082F04LogDown = N3.frac (-282884179303) (1916139076249) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt23 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282884179303 : Int) * 1916139076249 = (-282884179303 : Int) * 1916139076249 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082F04LogDown = q11EdgeS002G016082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082F04LogH0 : Rat := ((211722118042716116544177957825291208352507307743072468602373722046071442513625138206795405974056512658491228746714803095315588 : Rat) / 210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315)
def q11EdgeS002G016082F04LogH1 : Rat := ((19334672953666669694213650826656211457597390346575217583325681546627648628157585405208369677033780297 : Rat) / 57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315)
def q11EdgeS002G016082F04LogH2 : Rat := ((3167572870591197057944001552930703921676802254375785529685708880541666221088 : Rat) / 15590955055079551609564110724084226784513514262527418253809938179683434950315)
def q11EdgeS002G016082F04LogH3 : Rat := ((123418458172466695688827395969728707320014248847245 : Rat) / 849275625727029450895109660799231110675020824660063)
def q11EdgeS002G016082F04LogH4 : Rat := ((3737062698628315279736572 : Rat) / 33044300635755339323190009)
def q11EdgeS002G016082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F04LogP1 : Rat := ((80023458899931853565809 : Rat) / 3671588959528371035910001)
def q11EdgeS002G016082F04LogP2 : Rat := ((6403753974309082583248674557436692948293824481 : Rat) / 13480565487730626204684280330146525566270171820001)
def q11EdgeS002G016082F04LogP3 : Rat := ((512450542968398132998520528325557947419994352833467752024273828770129 : Rat) / 49495095412950957490679716584394370744487346865166407154952184697407730001)
def q11EdgeS002G016082F04LogP4 : Rat := ((41008064963479370317641303098103501280248378946113891515186910994386412695691252801634919361 : Rat) / 181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001)
def q11EdgeS002G016082F04LogP5 : Rat := ((3281607201170726838211314763685790940818135139719069181980632717533908628964943647617950331421496804490558021728049 : Rat) / 667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001)
def q11EdgeS002G016082F04LogP6 : Rat := ((262605558988606061191554803872137299000857269259004443208485572729332427135809551529776364680021107964460983618349903523177542360722676641 : Rat) / 2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001)
theorem q11EdgeS002G016082F04LogH6_exact : hsum (q11EdgeS002G016082F04LogY ^ 2) 6 0 = q11EdgeS002G016082F04LogH6 := by
  have hBridge1 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt2 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge6 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge8 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082F04LogH5_exact : hsum (q11EdgeS002G016082F04LogY ^ 2) 5 1 = q11EdgeS002G016082F04LogH5 := by
  have hBridge1 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt2 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge6 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge8 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80023458899931853565809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3671588959528371035910001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH6)) = q11EdgeS002G016082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 5 0 q11EdgeS002G016082F04LogH6 q11EdgeS002G016082F04LogH5 q11EdgeS002G016082F04LogH6_exact hBridge32
theorem q11EdgeS002G016082F04LogH4_exact : hsum (q11EdgeS002G016082F04LogY ^ 2) 4 2 = q11EdgeS002G016082F04LogH4 := by
  have hBridge1 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt2 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge6 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge8 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F04LogH4 = N3.frac (3737062698628315279736572) (33044300635755339323190009) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80023458899931853565809 : Int) * (1 : Int) * (3671588959528371035910001 : Int) = (7274859899993804869619 : Int) * 3671588959528371035910001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH5) = N3.frac (7274859899993804869619) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33044300635755339323190009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3671588959528371035910001 + (7274859899993804869619 : Int) * 9) * (33044300635755339323190009 : Int) = (3737062698628315279736572 : Int) * 9 * 3671588959528371035910001 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH5)) = N3.frac (3737062698628315279736572) (33044300635755339323190009) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33044300635755339323190009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33044300635755339323190009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3737062698628315279736572 : Int) * 33044300635755339323190009 = (3737062698628315279736572 : Int) * 33044300635755339323190009 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH5)) = q11EdgeS002G016082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 4 1 q11EdgeS002G016082F04LogH5 q11EdgeS002G016082F04LogH4 q11EdgeS002G016082F04LogH5_exact hBridge32
theorem q11EdgeS002G016082F04LogH3_exact : hsum (q11EdgeS002G016082F04LogY ^ 2) 3 3 = q11EdgeS002G016082F04LogH3 := by
  have hBridge1 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt2 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge6 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge8 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F04LogH3 = N3.frac (123418458172466695688827395969728707320014248847245) (849275625727029450895109660799231110675020824660063) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F04LogH4 = N3.frac (3737062698628315279736572) (33044300635755339323190009) := rfl
  have hInt19 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33044300635755339323190009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121325089389575635842158522971318730096431546380009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80023458899931853565809 : Int) * (3737062698628315279736572 : Int) * (121325089389575635842158522971318730096431546380009 : Int) = (299052683270151406666981856915711031940386066748 : Int) * 3671588959528371035910001 * 33044300635755339323190009 := rfl
  have hBridge23 : ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH4) = N3.frac (299052683270151406666981856915711031940386066748) (121325089389575635842158522971318730096431546380009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121325089389575635842158522971318730096431546380009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (849275625727029450895109660799231110675020824660063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121325089389575635842158522971318730096431546380009 + (299052683270151406666981856915711031940386066748 : Int) * 7) * (849275625727029450895109660799231110675020824660063 : Int) = (123418458172466695688827395969728707320014248847245 : Int) * 7 * 121325089389575635842158522971318730096431546380009 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH4)) = N3.frac (123418458172466695688827395969728707320014248847245) (849275625727029450895109660799231110675020824660063) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (849275625727029450895109660799231110675020824660063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (849275625727029450895109660799231110675020824660063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123418458172466695688827395969728707320014248847245 : Int) * 849275625727029450895109660799231110675020824660063 = (123418458172466695688827395969728707320014248847245 : Int) * 849275625727029450895109660799231110675020824660063 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH4)) = q11EdgeS002G016082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 3 2 q11EdgeS002G016082F04LogH4 q11EdgeS002G016082F04LogH3 q11EdgeS002G016082F04LogH4_exact hBridge32
theorem q11EdgeS002G016082F04LogH2_exact : hsum (q11EdgeS002G016082F04LogY ^ 2) 2 4 = q11EdgeS002G016082F04LogH2 := by
  have hBridge1 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt2 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge6 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge8 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F04LogH2 = N3.frac (3167572870591197057944001552930703921676802254375785529685708880541666221088) (15590955055079551609564110724084226784513514262527418253809938179683434950315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F04LogH3 = N3.frac (123418458172466695688827395969728707320014248847245) (849275625727029450895109660799231110675020824660063) := rfl
  have hInt19 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (849275625727029450895109660799231110675020824660063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118191011015910321912822144816845356902702852505483650761987635936686990063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80023458899931853565809 : Int) * (123418458172466695688827395969728707320014248847245 : Int) * (3118191011015910321912822144816845356902702852505483650761987635936686990063 : Int) = (9876371915057347206235881622771712954819880374060375784744248920995846205 : Int) * 3671588959528371035910001 * 849275625727029450895109660799231110675020824660063 := rfl
  have hBridge23 : ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH3) = N3.frac (9876371915057347206235881622771712954819880374060375784744248920995846205) (3118191011015910321912822144816845356902702852505483650761987635936686990063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3118191011015910321912822144816845356902702852505483650761987635936686990063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15590955055079551609564110724084226784513514262527418253809938179683434950315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3118191011015910321912822144816845356902702852505483650761987635936686990063 + (9876371915057347206235881622771712954819880374060375784744248920995846205 : Int) * 5) * (15590955055079551609564110724084226784513514262527418253809938179683434950315 : Int) = (3167572870591197057944001552930703921676802254375785529685708880541666221088 : Int) * 5 * 3118191011015910321912822144816845356902702852505483650761987635936686990063 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH3)) = N3.frac (3167572870591197057944001552930703921676802254375785529685708880541666221088) (15590955055079551609564110724084226784513514262527418253809938179683434950315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15590955055079551609564110724084226784513514262527418253809938179683434950315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15590955055079551609564110724084226784513514262527418253809938179683434950315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3167572870591197057944001552930703921676802254375785529685708880541666221088 : Int) * 15590955055079551609564110724084226784513514262527418253809938179683434950315 = (3167572870591197057944001552930703921676802254375785529685708880541666221088 : Int) * 15590955055079551609564110724084226784513514262527418253809938179683434950315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH3)) = q11EdgeS002G016082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 2 3 q11EdgeS002G016082F04LogH3 q11EdgeS002G016082F04LogH2 q11EdgeS002G016082F04LogH3_exact hBridge32
theorem q11EdgeS002G016082F04LogH1_exact : hsum (q11EdgeS002G016082F04LogY ^ 2) 1 5 = q11EdgeS002G016082F04LogH1 := by
  have hBridge1 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt2 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge6 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge8 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F04LogH1 = N3.frac (19334672953666669694213650826656211457597390346575217583325681546627648628157585405208369677033780297) (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F04LogH2 = N3.frac (3167572870591197057944001552930703921676802254375785529685708880541666221088) (15590955055079551609564110724084226784513514262527418253809938179683434950315) := rfl
  have hInt19 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15590955055079551609564110724084226784513514262527418253809938179683434950315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80023458899931853565809 : Int) * (3167572870591197057944001552930703921676802254375785529685708880541666221088 : Int) * (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 : Int) = (253480137422293817672011786802913266108782410268486164666819914609008379343612864345631138951580192 : Int) * 3671588959528371035910001 * 15590955055079551609564110724084226784513514262527418253809938179683434950315 := rfl
  have hBridge23 : ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH2) = N3.frac (253480137422293817672011786802913266108782410268486164666819914609008379343612864345631138951580192) (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 + (253480137422293817672011786802913266108782410268486164666819914609008379343612864345631138951580192 : Int) * 3) * (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 : Int) = (19334672953666669694213650826656211457597390346575217583325681546627648628157585405208369677033780297 : Int) * 3 * 57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH2)) = N3.frac (19334672953666669694213650826656211457597390346575217583325681546627648628157585405208369677033780297) (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19334672953666669694213650826656211457597390346575217583325681546627648628157585405208369677033780297 : Int) * 57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 = (19334672953666669694213650826656211457597390346575217583325681546627648628157585405208369677033780297 : Int) * 57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH2)) = q11EdgeS002G016082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 1 4 q11EdgeS002G016082F04LogH2 q11EdgeS002G016082F04LogH1 q11EdgeS002G016082F04LogH2_exact hBridge32
theorem q11EdgeS002G016082F04LogH0_exact : hsum (q11EdgeS002G016082F04LogY ^ 2) 0 6 = q11EdgeS002G016082F04LogH0 := by
  have hBridge1 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt2 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge6 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge8 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F04LogH0 = N3.frac (211722118042716116544177957825291208352507307743072468602373722046071442513625138206795405974056512658491228746714803095315588) (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F04LogH1 = N3.frac (19334672953666669694213650826656211457597390346575217583325681546627648628157585405208369677033780297) (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315) := rfl
  have hInt19 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80023458899931853565809 : Int) * (19334672953666669694213650826656211457597390346575217583325681546627648628157585405208369677033780297 : Int) * (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 : Int) = (1547227406451368757556740101447407497357201278883742139289593775813772463982572434241712004462725497275770910866906537065273 : Int) * 3671588959528371035910001 * 57243578448733127629624917119559894574465823808920194255976584896055920746441917622588215614246600315 := rfl
  have hBridge23 : ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH1) = N3.frac (1547227406451368757556740101447407497357201278883742139289593775813772463982572434241712004462725497275770910866906537065273) (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 + (1547227406451368757556740101447407497357201278883742139289593775813772463982572434241712004462725497275770910866906537065273 : Int) * 1) * (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 : Int) = (211722118042716116544177957825291208352507307743072468602373722046071442513625138206795405974056512658491228746714803095315588 : Int) * 1 * 210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH1)) = N3.frac (211722118042716116544177957825291208352507307743072468602373722046071442513625138206795405974056512658491228746714803095315588) (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211722118042716116544177957825291208352507307743072468602373722046071442513625138206795405974056512658491228746714803095315588 : Int) * 210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 = (211722118042716116544177957825291208352507307743072468602373722046071442513625138206795405974056512658491228746714803095315588 : Int) * 210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F04LogY ^ 2) * q11EdgeS002G016082F04LogH1)) = q11EdgeS002G016082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 0 5 q11EdgeS002G016082F04LogH1 q11EdgeS002G016082F04LogH0 q11EdgeS002G016082F04LogH1_exact hBridge32
theorem q11EdgeS002G016082F04LogP0_exact : (q11EdgeS002G016082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F04LogP0 := by
  have hBridge1 : q11EdgeS002G016082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082F04LogP1_exact : (q11EdgeS002G016082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F04LogP1 := by
  have hBridge1 : q11EdgeS002G016082F04LogP1 = N3.frac (80023458899931853565809) (3671588959528371035910001) := rfl
  have hBridge2 : q11EdgeS002G016082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt4 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge8 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge10 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80023458899931853565809 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1 * 3671588959528371035910001 := rfl
  have hBridge15 : (q11EdgeS002G016082F04LogP0 * (q11EdgeS002G016082F04LogY ^ 2)) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80023458899931853565809 : Int) * 3671588959528371035910001 = (80023458899931853565809 : Int) * 3671588959528371035910001 := rfl
  have hBridge19 : (q11EdgeS002G016082F04LogP0 * (q11EdgeS002G016082F04LogY ^ 2)) = q11EdgeS002G016082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 0 q11EdgeS002G016082F04LogP0 q11EdgeS002G016082F04LogP1 q11EdgeS002G016082F04LogP0_exact hBridge19
theorem q11EdgeS002G016082F04LogP2_exact : (q11EdgeS002G016082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F04LogP2 := by
  have hBridge1 : q11EdgeS002G016082F04LogP2 = N3.frac (6403753974309082583248674557436692948293824481) (13480565487730626204684280330146525566270171820001) := rfl
  have hBridge2 : q11EdgeS002G016082F04LogP1 = N3.frac (80023458899931853565809) (3671588959528371035910001) := rfl
  have hBridge3 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt4 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge8 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge10 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge9.trans hBridge8
  have hInt11 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13480565487730626204684280330146525566270171820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80023458899931853565809 : Int) * (80023458899931853565809 : Int) * (13480565487730626204684280330146525566270171820001 : Int) = (6403753974309082583248674557436692948293824481 : Int) * 3671588959528371035910001 * 3671588959528371035910001 := rfl
  have hBridge15 : (q11EdgeS002G016082F04LogP1 * (q11EdgeS002G016082F04LogY ^ 2)) = N3.frac (6403753974309082583248674557436692948293824481) (13480565487730626204684280330146525566270171820001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13480565487730626204684280330146525566270171820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13480565487730626204684280330146525566270171820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6403753974309082583248674557436692948293824481 : Int) * 13480565487730626204684280330146525566270171820001 = (6403753974309082583248674557436692948293824481 : Int) * 13480565487730626204684280330146525566270171820001 := rfl
  have hBridge19 : (q11EdgeS002G016082F04LogP1 * (q11EdgeS002G016082F04LogY ^ 2)) = q11EdgeS002G016082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 1 q11EdgeS002G016082F04LogP1 q11EdgeS002G016082F04LogP2 q11EdgeS002G016082F04LogP1_exact hBridge19
theorem q11EdgeS002G016082F04LogP3_exact : (q11EdgeS002G016082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F04LogP3 := by
  have hBridge1 : q11EdgeS002G016082F04LogP3 = N3.frac (512450542968398132998520528325557947419994352833467752024273828770129) (49495095412950957490679716584394370744487346865166407154952184697407730001) := rfl
  have hBridge2 : q11EdgeS002G016082F04LogP2 = N3.frac (6403753974309082583248674557436692948293824481) (13480565487730626204684280330146525566270171820001) := rfl
  have hBridge3 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt4 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge8 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge10 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge9.trans hBridge8
  have hInt11 : (13480565487730626204684280330146525566270171820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49495095412950957490679716584394370744487346865166407154952184697407730001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6403753974309082583248674557436692948293824481 : Int) * (80023458899931853565809 : Int) * (49495095412950957490679716584394370744487346865166407154952184697407730001 : Int) = (512450542968398132998520528325557947419994352833467752024273828770129 : Int) * 13480565487730626204684280330146525566270171820001 * 3671588959528371035910001 := rfl
  have hBridge15 : (q11EdgeS002G016082F04LogP2 * (q11EdgeS002G016082F04LogY ^ 2)) = N3.frac (512450542968398132998520528325557947419994352833467752024273828770129) (49495095412950957490679716584394370744487346865166407154952184697407730001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49495095412950957490679716584394370744487346865166407154952184697407730001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49495095412950957490679716584394370744487346865166407154952184697407730001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (512450542968398132998520528325557947419994352833467752024273828770129 : Int) * 49495095412950957490679716584394370744487346865166407154952184697407730001 = (512450542968398132998520528325557947419994352833467752024273828770129 : Int) * 49495095412950957490679716584394370744487346865166407154952184697407730001 := rfl
  have hBridge19 : (q11EdgeS002G016082F04LogP2 * (q11EdgeS002G016082F04LogY ^ 2)) = q11EdgeS002G016082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 2 q11EdgeS002G016082F04LogP2 q11EdgeS002G016082F04LogP3 q11EdgeS002G016082F04LogP2_exact hBridge19
theorem q11EdgeS002G016082F04LogP4_exact : (q11EdgeS002G016082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F04LogP4 := by
  have hBridge1 : q11EdgeS002G016082F04LogP4 = N3.frac (41008064963479370317641303098103501280248378946113891515186910994386412695691252801634919361) (181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001) := rfl
  have hBridge2 : q11EdgeS002G016082F04LogP3 = N3.frac (512450542968398132998520528325557947419994352833467752024273828770129) (49495095412950957490679716584394370744487346865166407154952184697407730001) := rfl
  have hBridge3 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt4 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge8 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge10 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge9.trans hBridge8
  have hInt11 : (49495095412950957490679716584394370744487346865166407154952184697407730001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (512450542968398132998520528325557947419994352833467752024273828770129 : Int) * (80023458899931853565809 : Int) * (181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001 : Int) = (41008064963479370317641303098103501280248378946113891515186910994386412695691252801634919361 : Int) * 49495095412950957490679716584394370744487346865166407154952184697407730001 * 3671588959528371035910001 := rfl
  have hBridge15 : (q11EdgeS002G016082F04LogP3 * (q11EdgeS002G016082F04LogY ^ 2)) = N3.frac (41008064963479370317641303098103501280248378946113891515186910994386412695691252801634919361) (181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41008064963479370317641303098103501280248378946113891515186910994386412695691252801634919361 : Int) * 181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001 = (41008064963479370317641303098103501280248378946113891515186910994386412695691252801634919361 : Int) * 181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001 := rfl
  have hBridge19 : (q11EdgeS002G016082F04LogP3 * (q11EdgeS002G016082F04LogY ^ 2)) = q11EdgeS002G016082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 3 q11EdgeS002G016082F04LogP3 q11EdgeS002G016082F04LogP4 q11EdgeS002G016082F04LogP3_exact hBridge19
theorem q11EdgeS002G016082F04LogP5_exact : (q11EdgeS002G016082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F04LogP5 := by
  have hBridge1 : q11EdgeS002G016082F04LogP5 = N3.frac (3281607201170726838211314763685790940818135139719069181980632717533908628964943647617950331421496804490558021728049) (667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001) := rfl
  have hBridge2 : q11EdgeS002G016082F04LogP4 = N3.frac (41008064963479370317641303098103501280248378946113891515186910994386412695691252801634919361) (181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001) := rfl
  have hBridge3 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt4 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge8 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge10 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge9.trans hBridge8
  have hInt11 : (181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41008064963479370317641303098103501280248378946113891515186910994386412695691252801634919361 : Int) * (80023458899931853565809 : Int) * (667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001 : Int) = (3281607201170726838211314763685790940818135139719069181980632717533908628964943647617950331421496804490558021728049 : Int) * 181725645868994055967063228950983792299891504155302203987227253638272764274418786103454652743640001 * 3671588959528371035910001 := rfl
  have hBridge15 : (q11EdgeS002G016082F04LogP4 * (q11EdgeS002G016082F04LogY ^ 2)) = N3.frac (3281607201170726838211314763685790940818135139719069181980632717533908628964943647617950331421496804490558021728049) (667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3281607201170726838211314763685790940818135139719069181980632717533908628964943647617950331421496804490558021728049 : Int) * 667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001 = (3281607201170726838211314763685790940818135139719069181980632717533908628964943647617950331421496804490558021728049 : Int) * 667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001 := rfl
  have hBridge19 : (q11EdgeS002G016082F04LogP4 * (q11EdgeS002G016082F04LogY ^ 2)) = q11EdgeS002G016082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 4 q11EdgeS002G016082F04LogP4 q11EdgeS002G016082F04LogP5 q11EdgeS002G016082F04LogP4_exact hBridge19
theorem q11EdgeS002G016082F04LogP6_exact : (q11EdgeS002G016082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F04LogP6 := by
  have hBridge1 : q11EdgeS002G016082F04LogP6 = N3.frac (262605558988606061191554803872137299000857269259004443208485572729332427135809551529776364680021107964460983618349903523177542360722676641) (2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001) := rfl
  have hBridge2 : q11EdgeS002G016082F04LogP5 = N3.frac (3281607201170726838211314763685790940818135139719069181980632717533908628964943647617950331421496804490558021728049) (667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001) := rfl
  have hBridge3 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hInt4 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge8 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge10 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge9.trans hBridge8
  have hInt11 : (667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3281607201170726838211314763685790940818135139719069181980632717533908628964943647617950331421496804490558021728049 : Int) * (80023458899931853565809 : Int) * (2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001 : Int) = (262605558988606061191554803872137299000857269259004443208485572729332427135809551529776364680021107964460983618349903523177542360722676641 : Int) * 667221875035761104084511802297916828111587639568853099882806756413516412856008145309694266570139006861001453447136179550001 * 3671588959528371035910001 := rfl
  have hBridge15 : (q11EdgeS002G016082F04LogP5 * (q11EdgeS002G016082F04LogY ^ 2)) = N3.frac (262605558988606061191554803872137299000857269259004443208485572729332427135809551529776364680021107964460983618349903523177542360722676641) (2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (262605558988606061191554803872137299000857269259004443208485572729332427135809551529776364680021107964460983618349903523177542360722676641 : Int) * 2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001 = (262605558988606061191554803872137299000857269259004443208485572729332427135809551529776364680021107964460983618349903523177542360722676641 : Int) * 2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001 := rfl
  have hBridge19 : (q11EdgeS002G016082F04LogP5 * (q11EdgeS002G016082F04LogY ^ 2)) = q11EdgeS002G016082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04LogY ^ 2) 5 q11EdgeS002G016082F04LogP5 q11EdgeS002G016082F04LogP6 q11EdgeS002G016082F04LogP5_exact hBridge19
def q11EdgeS002G016082F04LogPositive : QI := ⟨((4245703335919 : Rat) / 1099511627776), ((530712916999 : Rat) / 137438953472)⟩
theorem q11EdgeS002G016082F04LogPositive_exact : logPos q11EdgeS002G016082F04LogArgument q11EdgeS002G016082F04LogK = q11EdgeS002G016082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082F04LogArgument q11EdgeS002G016082F04LogK q11EdgeS002G016082F04LogDown q11EdgeS002G016082F04LogUp q11EdgeS002G016082F04LogY q11EdgeS002G016082F04LogH0 q11EdgeS002G016082F04LogP6 q11EdgeS002G016082F04LogPositive
    q11EdgeS002G016082F04LogDown_exact q11EdgeS002G016082F04LogUp_exact q11EdgeS002G016082F04LogY_exact q11EdgeS002G016082F04LogH0_exact q11EdgeS002G016082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F04LogDown = N3.frac (816627448473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082F04LogUp = N3.frac (408313724237) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082F04LogY = N3.frac (-282884179303) (1916139076249) := rfl
  have hBridge7 : q11EdgeS002G016082F04LogH0 = N3.frac (211722118042716116544177957825291208352507307743072468602373722046071442513625138206795405974056512658491228746714803095315588) (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315) := rfl
  have hBridge8 : q11EdgeS002G016082F04LogP6 = N3.frac (262605558988606061191554803872137299000857269259004443208485572729332427135809551529776364680021107964460983618349903523177542360722676641) (2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816627448473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816627448472 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916139076249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916139076248 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282884179303 : Int) * 1 < (0 : Int) * 1916139076249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282884179302 rfl
  have hBridge16 : q11EdgeS002G016082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082F04LogY) = N3.frac (282884179303) (1916139076249) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282884179303) (1916139076249))
  have hInt18 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282884179303 : Int) * (211722118042716116544177957825291208352507307743072468602373722046071442513625138206795405974056512658491228746714803095315588 : Int) * (402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 : Int) = (-59892837602806637325611082142190050131780208473209112464236725798696357970772190617019267516601679893139521958238458331019594195162875164 : Int) * 1916139076249 * 210174890636264747786621217723843800855150106464188726463084128270257670049642565772553693969593787161215457835847896558250315 := rfl
  have hBridge22 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0) = N3.frac (-59892837602806637325611082142190050131780208473209112464236725798696357970772190617019267516601679893139521958238458331019594195162875164) (402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-59892837602806637325611082142190050131780208473209112464236725798696357970772190617019267516601679893139521958238458331019594195162875164 : Int) * (402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 : Int) = (-119785675205613274651222164284380100263560416946418224928473451597392715941544381234038535033203359786279043916476916662039188390325750328 : Int) * 1 * 402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) = N3.frac (-119785675205613274651222164284380100263560416946418224928473451597392715941544381234038535033203359786279043916476916662039188390325750328) (402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4694089428452932165480044585633983474846905152852620857711284328434533336241038451679378505523948460502955172134737724623625496525433481314353545091012248616249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282884179303 : Int) * (262605558988606061191554803872137299000857269259004443208485572729332427135809551529776364680021107964460983618349903523177542360722676641 : Int) * (4694089428452932165480044585633983474846905152852620857711284328434533336241038451679378505523948460502955172134737724623625496525433481314353545091012248616249 : Int) = (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223 : Int) * 1916139076249 * 2449764469937118913212801666304516123722681514818015829933212210521802174145061749326413783725619000087275523581570192482111104652086233147715460001 := rfl
  have hBridge32 : ((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) = N3.frac (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223) (4694089428452932165480044585633983474846905152852620857711284328434533336241038451679378505523948460502955172134737724623625496525433481314353545091012248616249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916139076249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282884179303 : Int) * (-282884179303 : Int) * (3671588959528371035910001 : Int) = (80023458899931853565809 : Int) * 1916139076249 * 1916139076249 := rfl
  have hBridge37 : (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) = N3.frac (80023458899931853565809) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082F04LogY ^ 2) = (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogY) := pow_two q11EdgeS002G016082F04LogY
  have hBridge39 : (q11EdgeS002G016082F04LogY ^ 2) = N3.frac (80023458899931853565809) (3671588959528371035910001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3671588959528371035910001 - (80023458899931853565809 : Int) * 1) * (3671588959528371035910001 : Int) = (3591565500628439182344192 : Int) * 1 * 3671588959528371035910001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2)) = N3.frac (3591565500628439182344192) (3671588959528371035910001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4694089428452932165480044585633983474846905152852620857711284328434533336241038451679378505523948460502955172134737724623625496525433481314353545091012248616249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3671588959528371035910001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4591780243903401382219805851170825896403652568030188077787307433990414397336724381880418320050317750540794550088252419576144574806683123455545772973429576695808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3591565500628439182344192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223 : Int) * 3671588959528371035910001 * (4591780243903401382219805851170825896403652568030188077787307433990414397336724381880418320050317750540794550088252419576144574806683123455545772973429576695808 : Int) = (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223 : Int) * 4694089428452932165480044585633983474846905152852620857711284328434533336241038451679378505523948460502955172134737724623625496525433481314353545091012248616249 * (3591565500628439182344192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))) = N3.frac (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223) (4591780243903401382219805851170825896403652568030188077787307433990414397336724381880418320050317750540794550088252419576144574806683123455545772973429576695808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4591780243903401382219805851170825896403652568030188077787307433990414397336724381880418320050317750540794550088252419576144574806683123455545772973429576695808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2295890121951700691109902925585412948201826284015094038893653716995207198668362190940209160025158875270397275044126209788072287403341561727772886486714788347904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223 : Int) * (2295890121951700691109902925585412948201826284015094038893653716995207198668362190940209160025158875270397275044126209788072287403341561727772886486714788347904 : Int) = (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223 : Int) * 1 * 4591780243903401382219805851170825896403652568030188077787307433990414397336724381880418320050317750540794550088252419576144574806683123455545772973429576695808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2)))) = N3.frac (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223) (2295890121951700691109902925585412948201826284015094038893653716995207198668362190940209160025158875270397275044126209788072287403341561727772886486714788347904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G016082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G016082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G016082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408313724237 : Int) * 1099511627776 - (816627448473 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G016082F04LogUp - q11EdgeS002G016082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816627448473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816627448473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816627448473 : Int) = (1 : Int) * 1099511627776 * (816627448473 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082F04LogUp - q11EdgeS002G016082F04LogDown) / q11EdgeS002G016082F04LogDown) = N3.frac (1) (816627448473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2295890121951700691109902925585412948201826284015094038893653716995207198668362190940209160025158875270397275044126209788072287403341561727772886486714788347904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-119785675205613274651222164284380100263560416946418224928473451597392715941544381234038535033203359786279043916476916662039188390325750328 : Int) * 2295890121951700691109902925585412948201826284015094038893653716995207198668362190940209160025158875270397275044126209788072287403341561727772886486714788347904 - (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223 : Int) * 402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435) * (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 : Int) = (-71703016430794139820683661158161425365805152973929608457924160526398775008892914805946834606996292662901307305575980639360125045965313858054604177526185770410911 : Int) * 402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 * 2295890121951700691109902925585412948201826284015094038893653716995207198668362190940209160025158875270397275044126209788072287403341561727772886486714788347904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))))) = N3.frac (-71703016430794139820683661158161425365805152973929608457924160526398775008892914805946834606996292662901307305575980639360125045965313858054604177526185770410911) (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-71703016430794139820683661158161425365805152973929608457924160526398775008892914805946834606996292662901307305575980639360125045965313858054604177526185770410911 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920) * (22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 : Int) = (88774922891630513306691038967727266417030215877849113935916005496291774930270043502900607881969390147186030972374695225212675767931727970717955201611478440614093250386292081809 : Int) * 241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))))) + ((q11EdgeS002G016082F04LogK : Rat) * L2.lo)) = N3.frac (88774922891630513306691038967727266417030215877849113935916005496291774930270043502900607881969390147186030972374695225212675767931727970717955201611478440614093250386292081809) (22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2295890121951700691109902925585412948201826284015094038893653716995207198668362190940209160025158875270397275044126209788072287403341561727772886486714788347904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-119785675205613274651222164284380100263560416946418224928473451597392715941544381234038535033203359786279043916476916662039188390325750328 : Int) * 2295890121951700691109902925585412948201826284015094038893653716995207198668362190940209160025158875270397275044126209788072287403341561727772886486714788347904 + (74286958034897380348144378967916686376392630507775162859862913367053121405378531907009275089634607327243302241641039829243307309473551563570733761223 : Int) * 402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435) * (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 : Int) = (-71703016415193878633355211285051105782542648834887156051291376325827563201811759310817342906524344894078039766854887168615506681824219323065158349176331680554081 : Int) * 402724320794506933683659347490229566952152441254524589924173762543344958110129139952051260200650081224860903417641197188795465003813268435 * 2295890121951700691109902925585412948201826284015094038893653716995207198668362190940209160025158875270397275044126209788072287403341561727772886486714788347904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))))) = N3.frac (-71703016415193878633355211285051105782542648834887156051291376325827563201811759310817342906524344894078039766854887168615506681824219323065158349176331680554081) (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816627448473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-71703016415193878633355211285051105782542648834887156051291376325827563201811759310817342906524344894078039766854887168615506681824219323065158349176331680554081 : Int) * 816627448473 + (1 : Int) * 241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920) * (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 : Int) = (-71703016414898678584354043068881879933868475280610166247430939960899198413767823502385642490962844363615767170067598216751564952307306058455111969960255887187041 : Int) * 241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 * 816627448473 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))))) + ((q11EdgeS002G016082F04LogUp - q11EdgeS002G016082F04LogDown) / q11EdgeS002G016082F04LogDown)) = N3.frac (-71703016414898678584354043068881879933868475280610166247430939960899198413767823502385642490962844363615767170067598216751564952307306058455111969960255887187041) (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-71703016414898678584354043068881879933868475280610166247430939960899198413767823502385642490962844363615767170067598216751564952307306058455111969960255887187041 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920) * (22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 : Int) = (88774922893146422619680848849520204350697963045096719485524271480295708440061235857605290484965693369802023700257484123111245864609108276176594131801568149620628486600608480111 : Int) * 241068462804928572566539807186468359561191759821584874083833640284496755860178030048721961802641681903391713879633252027747590177350863981416153081105052776529920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))))) + ((q11EdgeS002G016082F04LogUp - q11EdgeS002G016082F04LogDown) / q11EdgeS002G016082F04LogDown)) + ((q11EdgeS002G016082F04LogK : Rat) * L2.hi)) = N3.frac (88774922893146422619680848849520204350697963045096719485524271480295708440061235857605290484965693369802023700257484123111245864609108276176594131801568149620628486600608480111) (22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245703335919 : Int) * 22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 ≤ (88774922891630513306691038967727266417030215877849113935916005496291774930270043502900607881969390147186030972374695225212675767931727970717955201611478440614093250386292081809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393567308145449102753292718009522132786668997912700972491496554717121989553863638588462643322202597319315884684301186532996707269142634742103956039080730486747666793348726784 rfl
  have hInt115 : (88774922891630513306691038967727266417030215877849113935916005496291774930270043502900607881969390147186030972374695225212675767931727970717955201611478440614093250386292081809 : Int) * 1099511627776 < ((4245703335919 : Int)+1) * 22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22596512839114126985822052053038867260179769278529337953045006310549368551921244512725506187038370399143669524063681985668883764661443606161383543303365861513252333206651273215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))))) + ((q11EdgeS002G016082F04LogK : Rat) * L2.lo))) = N3.frac (4245703335919) 1099511627776 := root129_rdn_cert (4245703335919 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245703335992 : Int)-1) * 22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 < (88774922893146422619680848849520204350697963045096719485524271480295708440061235857605290484965693369802023700257484123111245864609108276176594131801568149620628486600608480111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11867712991679695156251802030888087650430804582241549550798601592916542792618017333876838066345608056568209717867385528581711502499121664439769056624651498390434758914931163135 rfl
  have hInt119 : (88774922893146422619680848849520204350697963045096719485524271480295708440061235857605290484965693369802023700257484123111245864609108276176594131801568149620628486600608480111 : Int) * 1099511627776 ≤ (4245703335992 : Int) * 22990080147259576088575344771048389392966438276442038925536502865266490541475108151313968830360572996462985408747983172201880471930586240903487499342446592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11122367155579880932323542740160301742535633694200489374737901272349947748857090817437130764014964939894775690880597643620168969431464576463718442717795093609565241085068836864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))))) + ((q11EdgeS002G016082F04LogUp - q11EdgeS002G016082F04LogDown) / q11EdgeS002G016082F04LogDown)) + ((q11EdgeS002G016082F04LogK : Rat) * L2.hi))) = N3.frac (4245703335992) 1099511627776 := root129_rup_cert (4245703335992 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082F04LogPositive.lo = N3.frac (4245703335919) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G016082F04LogPositive.hi = N3.frac (530712916999) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245703335919 : Int) * 1099511627776 = (4245703335919 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))))) + ((q11EdgeS002G016082F04LogK : Rat) * L2.lo))) = q11EdgeS002G016082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245703335992 : Int) * 137438953472 = (530712916999 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082F04LogY * q11EdgeS002G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F04LogY) * q11EdgeS002G016082F04LogP6) / ((1 : Rat) - (q11EdgeS002G016082F04LogY ^ 2))))) + ((q11EdgeS002G016082F04LogUp - q11EdgeS002G016082F04LogDown) / q11EdgeS002G016082F04LogDown)) + ((q11EdgeS002G016082F04LogK : Rat) * L2.hi))) = q11EdgeS002G016082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082F04LogValue : QI := ⟨((4245703335919 : Rat) / 1099511627776), ((530712916999 : Rat) / 137438953472)⟩
theorem q11EdgeS002G016082F04LogValue_exact : logI q11EdgeS002G016082F04LogArgument = q11EdgeS002G016082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082F04LogArgument q11EdgeS002G016082F04LogK q11EdgeS002G016082F04LogPositive q11EdgeS002G016082F04LogValue q11EdgeS002G016082F04LogK_exact q11EdgeS002G016082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F04LogArgument = N3.frac (293323459799205441252286404084473868689081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (293323459799205441252286404084473868689081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293323459799205441252286404084473868689080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F04LogPositive.lo = N3.frac (4245703335919) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G016082F04LogPositive.hi = N3.frac (530712916999) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G016082F04LogValue.lo = N3.frac (4245703335919) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G016082F04LogValue.hi = N3.frac (530712916999) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4245703335919 : Int) * 1099511627776 = (4245703335919 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G016082F04LogPositive.lo = q11EdgeS002G016082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530712916999 : Int) * 137438953472 = (530712916999 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G016082F04LogPositive.hi = q11EdgeS002G016082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082F04AtanMagnitude : Rat := ((541430951852524270741 : Rat) / 13265902731250000000)
def q11EdgeS002G016082F04AtanReduced : Rat := ((13265902731250000000 : Rat) / 541430951852524270741)
def q11EdgeS002G016082F04AtanRatio : Rat := ((13265902731250000000 : Rat) / 541430951852524270741)
def q11EdgeS002G016082F04AtanDown : Rat := ((6734937417 : Rat) / 274877906944)
def q11EdgeS002G016082F04AtanUp : Rat := ((26939749669 : Rat) / 1099511627776)
def q11EdgeS002G016082F04AtanIndex : Nat := 0
theorem q11EdgeS002G016082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082F04AtanArgument = q11EdgeS002G016082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082F04AtanArgument = N3.frac (541430951852524270741) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (541430951852524270741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541430951852524270741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082F04AtanMagnitude = N3.frac (541430951852524270741) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541430951852524270741 : Int) * 13265902731250000000 = (541430951852524270741 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082F04AtanArgument = q11EdgeS002G016082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082F04AtanMagnitude = q11EdgeS002G016082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G016082F04AtanMagnitude = N3.frac (541430951852524270741) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (541430951852524270741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528165049121274270740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (541430951852524270741 : Int) = (13265902731250000000 : Int) * 1 * (541430951852524270741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082F04AtanMagnitude) = N3.frac (13265902731250000000) (541430951852524270741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082F04AtanReduced = N3.frac (13265902731250000000) (541430951852524270741) := rfl
  have hInt14 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 541430951852524270741 = (13265902731250000000 : Int) * 541430951852524270741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082F04AtanMagnitude) = q11EdgeS002G016082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082F04AtanIndex_exact : atIdx q11EdgeS002G016082F04AtanReduced = q11EdgeS002G016082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G016082F04AtanReduced = N3.frac (13265902731250000000) (541430951852524270741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (541430951852524270741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541430951852524270740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 541430951852524270741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435303730002524270740 rfl
  have hBridge13 : q11EdgeS002G016082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082F04AtanIndex]
theorem q11EdgeS002G016082F04AtanRatio_exact : (q11EdgeS002G016082F04AtanReduced - (q11EdgeS002G016082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082F04AtanReduced * ((q11EdgeS002G016082F04AtanIndex : Rat) / 4)) = q11EdgeS002G016082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G016082F04AtanReduced = N3.frac (13265902731250000000) (541430951852524270741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 541430951852524270741) * (541430951852524270741 : Int) = (13265902731250000000 : Int) * 541430951852524270741 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082F04AtanReduced - ((q11EdgeS002G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (541430951852524270741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 541430951852524270741 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082F04AtanReduced * ((q11EdgeS002G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082F04AtanReduced * ((q11EdgeS002G016082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (541430951852524270741 : Int) = (13265902731250000000 : Int) * 541430951852524270741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F04AtanReduced - ((q11EdgeS002G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F04AtanReduced * ((q11EdgeS002G016082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (541430951852524270741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082F04AtanRatio = N3.frac (13265902731250000000) (541430951852524270741) := rfl
  have hInt35 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (541430951852524270741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 541430951852524270741 = (13265902731250000000 : Int) * 541430951852524270741 := rfl
  have hBridge38 : ((q11EdgeS002G016082F04AtanReduced - ((q11EdgeS002G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F04AtanReduced * ((q11EdgeS002G016082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082F04AtanDown_exact : rdn q11EdgeS002G016082F04AtanRatio = q11EdgeS002G016082F04AtanDown := by
  have hBridge1 : q11EdgeS002G016082F04AtanRatio = N3.frac (13265902731250000000) (541430951852524270741) := rfl
  have hInt2 : 0 < (541430951852524270741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26939749668 : Int) * 541430951852524270741 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540807055543203136012 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((26939749668 : Int)+1) * 541430951852524270741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623896309321134728 rfl
  have hBridge5 : (rdn q11EdgeS002G016082F04AtanRatio) = N3.frac (26939749668) 1099511627776 := root129_rdn_cert (26939749668 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26939749668 : Int) * 274877906944 = (6734937417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082F04AtanRatio) = q11EdgeS002G016082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082F04AtanUp_exact : rup q11EdgeS002G016082F04AtanRatio = q11EdgeS002G016082F04AtanUp := by
  have hBridge1 : q11EdgeS002G016082F04AtanRatio = N3.frac (13265902731250000000) (541430951852524270741) := rfl
  have hInt2 : 0 < (541430951852524270741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26939749669 : Int)-1) * 541430951852524270741 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540807055543203136011 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (26939749669 : Int) * 541430951852524270741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623896309321134729 rfl
  have hBridge5 : (rup q11EdgeS002G016082F04AtanRatio) = N3.frac (26939749669) 1099511627776 := root129_rup_cert (26939749669 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F04AtanUp = N3.frac (26939749669) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26939749669 : Int) * 1099511627776 = (26939749669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082F04AtanRatio) = q11EdgeS002G016082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082F04AtanH0 : Rat := ((947921117093388838282337055505175563387913944947382221856599887329276352002035620517890152994134886351772478405624237 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G016082F04AtanH1 : Rat := ((12543623762844577610131061090670074607518558971667530617547919727384124624178732805893792478121 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G016082F04AtanH2 : Rat := ((33200418344694136692788311034750536578534447011166452199712761657695117 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G016082F04AtanH3 : Rat := ((62769590785114797811264203096849086621213593191 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G016082F04AtanH4 : Rat := ((830728266546959397923495 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G016082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F04AtanP1 : Rat := ((45359382010906631889 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G016082F04AtanP2 : Rat := ((2057473536411360164492019815162151708321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G016082F04AtanP3 : Rat := ((93325728115413901323774106139422380081752227149829645248369 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G016082F04AtanP4 : Rat := ((4233197353033068600583092490698378977330085311279811381374357937741418660639041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G016082F04AtanP5 : Rat := ((192015215863785742529074771897563379366772055761685389870802068916747939180525458232887433688978449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G016082F04AtanP6 : Rat := ((8709691528272156738043132944795592610751697579019829293333125747935383405856799980351937558237190330778103259697160161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G016082F04AtanH6_exact : hsum (-q11EdgeS002G016082F04AtanDown ^ 2) 6 0 = q11EdgeS002G016082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge8 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (-45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082F04AtanH5_exact : hsum (-q11EdgeS002G016082F04AtanDown ^ 2) 5 1 = q11EdgeS002G016082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge8 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (-45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-45359382010906631889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH6)) = q11EdgeS002G016082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F04AtanDown ^ 2) 5 0 q11EdgeS002G016082F04AtanH6 q11EdgeS002G016082F04AtanH5 q11EdgeS002G016082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3a70ececd837a7ea : q11EdgeS002G016082F04AtanH4 = N3.frac (830728266546959397923495) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanH4_exact : hsum (-q11EdgeS002G016082F04AtanDown ^ 2) 4 2 = q11EdgeS002G016082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge8 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (-45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F04AtanH4 = N3.frac (830728266546959397923495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a70ececd837a7ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-45359382010906631889 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-45359382010906631889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH5) = N3.frac (-45359382010906631889) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-45359382010906631889 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830728266546959397923495 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH5)) = N3.frac (830728266546959397923495) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830728266546959397923495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830728266546959397923495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH5)) = q11EdgeS002G016082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F04AtanDown ^ 2) 4 1 q11EdgeS002G016082F04AtanH5 q11EdgeS002G016082F04AtanH4 q11EdgeS002G016082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c6510c901d8b3d5 : q11EdgeS002G016082F04AtanH3 = N3.frac (62769590785114797811264203096849086621213593191) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanH3_exact : hsum (-q11EdgeS002G016082F04AtanDown ^ 2) 3 3 = q11EdgeS002G016082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge8 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (-45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F04AtanH3 = N3.frac (62769590785114797811264203096849086621213593191) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3c6510c901d8b3d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F04AtanH4 = N3.frac (830728266546959397923495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a70ececd837a7ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-45359382010906631889 : Int) * (830728266546959397923495 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-4186813421062422185768508418385625661036895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH4) = N3.frac (-4186813421062422185768508418385625661036895) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-4186813421062422185768508418385625661036895 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62769590785114797811264203096849086621213593191 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH4)) = N3.frac (62769590785114797811264203096849086621213593191) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62769590785114797811264203096849086621213593191 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62769590785114797811264203096849086621213593191 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH4)) = q11EdgeS002G016082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F04AtanDown ^ 2) 3 2 q11EdgeS002G016082F04AtanH4 q11EdgeS002G016082F04AtanH3 q11EdgeS002G016082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b24bb300e6d8124 : q11EdgeS002G016082F04AtanH2 = N3.frac (33200418344694136692788311034750536578534447011166452199712761657695117) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanH2_exact : hsum (-q11EdgeS002G016082F04AtanDown ^ 2) 2 4 = q11EdgeS002G016082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge8 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (-45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F04AtanH2 = N3.frac (33200418344694136692788311034750536578534447011166452199712761657695117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0b24bb300e6d8124
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F04AtanH3 = N3.frac (62769590785114797811264203096849086621213593191) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3c6510c901d8b3d5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-45359382010906631889 : Int) * (62769590785114797811264203096849086621213593191 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-2847189847090306848290310491529682277302983480706619401377233867799 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH3) = N3.frac (-2847189847090306848290310491529682277302983480706619401377233867799) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-2847189847090306848290310491529682277302983480706619401377233867799 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33200418344694136692788311034750536578534447011166452199712761657695117 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH3)) = N3.frac (33200418344694136692788311034750536578534447011166452199712761657695117) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33200418344694136692788311034750536578534447011166452199712761657695117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33200418344694136692788311034750536578534447011166452199712761657695117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH3)) = q11EdgeS002G016082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F04AtanDown ^ 2) 2 3 q11EdgeS002G016082F04AtanH3 q11EdgeS002G016082F04AtanH2 q11EdgeS002G016082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_742265b3152d6678 : q11EdgeS002G016082F04AtanH1 = N3.frac (12543623762844577610131061090670074607518558971667530617547919727384124624178732805893792478121) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanH1_exact : hsum (-q11EdgeS002G016082F04AtanDown ^ 2) 1 5 = q11EdgeS002G016082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge8 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (-45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F04AtanH1 = N3.frac (12543623762844577610131061090670074607518558971667530617547919727384124624178732805893792478121) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_742265b3152d6678
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F04AtanH2 = N3.frac (33200418344694136692788311034750536578534447011166452199712761657695117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0b24bb300e6d8124
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-45359382010906631889 : Int) * (33200418344694136692788311034750536578534447011166452199712761657695117 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1505950458618893760854783310564954852828777771545562123568480212954727454473768065311786013 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH2) = N3.frac (-1505950458618893760854783310564954852828777771545562123568480212954727454473768065311786013) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1505950458618893760854783310564954852828777771545562123568480212954727454473768065311786013 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12543623762844577610131061090670074607518558971667530617547919727384124624178732805893792478121 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH2)) = N3.frac (12543623762844577610131061090670074607518558971667530617547919727384124624178732805893792478121) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12543623762844577610131061090670074607518558971667530617547919727384124624178732805893792478121 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12543623762844577610131061090670074607518558971667530617547919727384124624178732805893792478121 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH2)) = q11EdgeS002G016082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F04AtanDown ^ 2) 1 4 q11EdgeS002G016082F04AtanH2 q11EdgeS002G016082F04AtanH1 q11EdgeS002G016082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_02cfed861ef17fc9 : q11EdgeS002G016082F04AtanH0 = N3.frac (947921117093388838282337055505175563387913944947382221856599887329276352002035620517890152994134886351772478405624237) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanH0_exact : hsum (-q11EdgeS002G016082F04AtanDown ^ 2) 0 6 = q11EdgeS002G016082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge8 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (-45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F04AtanH0 = N3.frac (947921117093388838282337055505175563387913944947382221856599887329276352002035620517890152994134886351772478405624237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_02cfed861ef17fc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F04AtanH1 = N3.frac (12543623762844577610131061090670074607518558971667530617547919727384124624178732805893792478121) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_742265b3152d6678
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-45359382010906631889 : Int) * (12543623762844577610131061090670074607518558971667530617547919727384124624178732805893792478121 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-189657007353317763127346904530143796817281248192588590905922710386328124616009819265628764033396255137007611133523 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH1) = N3.frac (-189657007353317763127346904530143796817281248192588590905922710386328124616009819265628764033396255137007611133523) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-189657007353317763127346904530143796817281248192588590905922710386328124616009819265628764033396255137007611133523 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947921117093388838282337055505175563387913944947382221856599887329276352002035620517890152994134886351772478405624237 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH1)) = N3.frac (947921117093388838282337055505175563387913944947382221856599887329276352002035620517890152994134886351772478405624237) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947921117093388838282337055505175563387913944947382221856599887329276352002035620517890152994134886351772478405624237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947921117093388838282337055505175563387913944947382221856599887329276352002035620517890152994134886351772478405624237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F04AtanDown ^ 2)) * q11EdgeS002G016082F04AtanH1)) = q11EdgeS002G016082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F04AtanDown ^ 2) 0 5 q11EdgeS002G016082F04AtanH1 q11EdgeS002G016082F04AtanH0 q11EdgeS002G016082F04AtanH1_exact hBridge33
theorem q11EdgeS002G016082F04AtanP0_exact : (q11EdgeS002G016082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G016082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b7aec8e589549a7 : q11EdgeS002G016082F04AtanP1 = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanP1_exact : (q11EdgeS002G016082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G016082F04AtanP1 = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3b7aec8e589549a7
  have hBridge2 : q11EdgeS002G016082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge10 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (45359382010906631889 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F04AtanP0 * (q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45359382010906631889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (45359382010906631889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F04AtanP0 * (q11EdgeS002G016082F04AtanDown ^ 2)) = q11EdgeS002G016082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04AtanDown ^ 2) 0 q11EdgeS002G016082F04AtanP0 q11EdgeS002G016082F04AtanP1 q11EdgeS002G016082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3e3657c65150b3a7 : q11EdgeS002G016082F04AtanP2 = N3.frac (2057473536411360164492019815162151708321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanP2_exact : (q11EdgeS002G016082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G016082F04AtanP2 = N3.frac (2057473536411360164492019815162151708321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3e3657c65150b3a7
  have hBridge2 : q11EdgeS002G016082F04AtanP1 = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3b7aec8e589549a7
  have hBridge3 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge10 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45359382010906631889 : Int) * (45359382010906631889 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2057473536411360164492019815162151708321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F04AtanP1 * (q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (2057473536411360164492019815162151708321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2057473536411360164492019815162151708321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2057473536411360164492019815162151708321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F04AtanP1 * (q11EdgeS002G016082F04AtanDown ^ 2)) = q11EdgeS002G016082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04AtanDown ^ 2) 1 q11EdgeS002G016082F04AtanP1 q11EdgeS002G016082F04AtanP2 q11EdgeS002G016082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e1bf57f313e2bf3e : q11EdgeS002G016082F04AtanP3 = N3.frac (93325728115413901323774106139422380081752227149829645248369) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanP3_exact : (q11EdgeS002G016082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G016082F04AtanP3 = N3.frac (93325728115413901323774106139422380081752227149829645248369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e1bf57f313e2bf3e
  have hBridge2 : q11EdgeS002G016082F04AtanP2 = N3.frac (2057473536411360164492019815162151708321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3e3657c65150b3a7
  have hBridge3 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge10 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2057473536411360164492019815162151708321 : Int) * (45359382010906631889 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (93325728115413901323774106139422380081752227149829645248369 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F04AtanP2 * (q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (93325728115413901323774106139422380081752227149829645248369) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93325728115413901323774106139422380081752227149829645248369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (93325728115413901323774106139422380081752227149829645248369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F04AtanP2 * (q11EdgeS002G016082F04AtanDown ^ 2)) = q11EdgeS002G016082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04AtanDown ^ 2) 2 q11EdgeS002G016082F04AtanP2 q11EdgeS002G016082F04AtanP3 q11EdgeS002G016082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ace646b403c6123f : q11EdgeS002G016082F04AtanP4 = N3.frac (4233197353033068600583092490698378977330085311279811381374357937741418660639041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanP4_exact : (q11EdgeS002G016082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G016082F04AtanP4 = N3.frac (4233197353033068600583092490698378977330085311279811381374357937741418660639041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ace646b403c6123f
  have hBridge2 : q11EdgeS002G016082F04AtanP3 = N3.frac (93325728115413901323774106139422380081752227149829645248369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e1bf57f313e2bf3e
  have hBridge3 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge10 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93325728115413901323774106139422380081752227149829645248369 : Int) * (45359382010906631889 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4233197353033068600583092490698378977330085311279811381374357937741418660639041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F04AtanP3 * (q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (4233197353033068600583092490698378977330085311279811381374357937741418660639041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4233197353033068600583092490698378977330085311279811381374357937741418660639041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4233197353033068600583092490698378977330085311279811381374357937741418660639041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F04AtanP3 * (q11EdgeS002G016082F04AtanDown ^ 2)) = q11EdgeS002G016082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04AtanDown ^ 2) 3 q11EdgeS002G016082F04AtanP3 q11EdgeS002G016082F04AtanP4 q11EdgeS002G016082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e0c39bd55957195 : q11EdgeS002G016082F04AtanP5 = N3.frac (192015215863785742529074771897563379366772055761685389870802068916747939180525458232887433688978449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanP5_exact : (q11EdgeS002G016082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G016082F04AtanP5 = N3.frac (192015215863785742529074771897563379366772055761685389870802068916747939180525458232887433688978449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e0c39bd55957195
  have hBridge2 : q11EdgeS002G016082F04AtanP4 = N3.frac (4233197353033068600583092490698378977330085311279811381374357937741418660639041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ace646b403c6123f
  have hBridge3 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge10 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4233197353033068600583092490698378977330085311279811381374357937741418660639041 : Int) * (45359382010906631889 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (192015215863785742529074771897563379366772055761685389870802068916747939180525458232887433688978449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F04AtanP4 * (q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (192015215863785742529074771897563379366772055761685389870802068916747939180525458232887433688978449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192015215863785742529074771897563379366772055761685389870802068916747939180525458232887433688978449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (192015215863785742529074771897563379366772055761685389870802068916747939180525458232887433688978449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F04AtanP4 * (q11EdgeS002G016082F04AtanDown ^ 2)) = q11EdgeS002G016082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04AtanDown ^ 2) 4 q11EdgeS002G016082F04AtanP4 q11EdgeS002G016082F04AtanP5 q11EdgeS002G016082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_852bcc919ee90d18 : q11EdgeS002G016082F04AtanP6 = N3.frac (8709691528272156738043132944795592610751697579019829293333125747935383405856799980351937558237190330778103259697160161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanP6_exact : (q11EdgeS002G016082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G016082F04AtanP6 = N3.frac (8709691528272156738043132944795592610751697579019829293333125747935383405856799980351937558237190330778103259697160161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_852bcc919ee90d18
  have hBridge2 : q11EdgeS002G016082F04AtanP5 = N3.frac (192015215863785742529074771897563379366772055761685389870802068916747939180525458232887433688978449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e0c39bd55957195
  have hBridge3 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6734937417 : Int) * (6734937417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45359382010906631889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F04AtanDown ^ 2) = (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanDown) := pow_two q11EdgeS002G016082F04AtanDown
  have hBridge10 : (q11EdgeS002G016082F04AtanDown ^ 2) = N3.frac (45359382010906631889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192015215863785742529074771897563379366772055761685389870802068916747939180525458232887433688978449 : Int) * (45359382010906631889 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8709691528272156738043132944795592610751697579019829293333125747935383405856799980351937558237190330778103259697160161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F04AtanP5 * (q11EdgeS002G016082F04AtanDown ^ 2)) = N3.frac (8709691528272156738043132944795592610751697579019829293333125747935383405856799980351937558237190330778103259697160161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8709691528272156738043132944795592610751697579019829293333125747935383405856799980351937558237190330778103259697160161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8709691528272156738043132944795592610751697579019829293333125747935383405856799980351937558237190330778103259697160161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F04AtanP5 * (q11EdgeS002G016082F04AtanDown ^ 2)) = q11EdgeS002G016082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F04AtanDown ^ 2) 5 q11EdgeS002G016082F04AtanP5 q11EdgeS002G016082F04AtanP6 q11EdgeS002G016082F04AtanP5_exact hBridge19
def q11EdgeS002G016082F04AtanSeries : QI := ⟨((482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Rat) / (385 * 2 ^ 494)), ((482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS002G016082F04AtanShifted : QI := ⟨((482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Rat) / (385 * 2 ^ 494)), ((482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS002G016082F04AtanPositive : QI := ⟨((580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039 : Rat) / (7343292236328125 * 2 ^ 494)), ((580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473 : Rat) / (7343292236328125 * 2 ^ 494))⟩
def q11EdgeS002G016082F04AtanValue : QI := ⟨((850087232725 : Rat) / 549755813888), ((425043616363 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2cd7bebaf0e7ffd1 : q11EdgeS002G016082F04AtanSeries.lo = N3.frac (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8858df6f0f2d43ea : q11EdgeS002G016082F04AtanSeries.hi = N3.frac (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanSeries_exact : atser q11EdgeS002G016082F04AtanRatio = q11EdgeS002G016082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082F04AtanRatio q11EdgeS002G016082F04AtanDown q11EdgeS002G016082F04AtanUp q11EdgeS002G016082F04AtanH0 q11EdgeS002G016082F04AtanP6 q11EdgeS002G016082F04AtanSeries
    q11EdgeS002G016082F04AtanDown_exact q11EdgeS002G016082F04AtanUp_exact q11EdgeS002G016082F04AtanH0_exact q11EdgeS002G016082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F04AtanDown = N3.frac (6734937417) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G016082F04AtanUp = N3.frac (26939749669) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082F04AtanH0 = N3.frac (947921117093388838282337055505175563387913944947382221856599887329276352002035620517890152994134886351772478405624237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_02cfed861ef17fc9
  have hBridge7 : q11EdgeS002G016082F04AtanP6 = N3.frac (8709691528272156738043132944795592610751697579019829293333125747935383405856799980351937558237190330778103259697160161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_852bcc919ee90d18
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6734937417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6734937417 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6734937417 : Int) * (947921117093388838282337055505175563387913944947382221856599887329276352002035620517890152994134886351772478405624237 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (6384189399876702770277873845327412739015316913402202622182609789571927502631772560792751309296053627635595089084863177013375829 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanH0) = N3.frac (6384189399876702770277873845327412739015316913402202622182609789571927502631772560792751309296053627635595089084863177013375829) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6734937417 : Int) * (8709691528272156738043132944795592610751697579019829293333125747935383405856799980351937558237190330778103259697160161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (58659227364288061774335363429809232090840324521208962492621937245336124198345859131557129089419269719708054368024072056960644137 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanP6) = N3.frac (58659227364288061774335363429809232090840324521208962492621937245336124198345859131557129089419269719708054368024072056960644137) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (58659227364288061774335363429809232090840324521208962492621937245336124198345859131557129089419269719708054368024072056960644137 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4512248258791389367256566417677633237756948040092997114817072095795086476795835317812086853032251516900619566771082465920049549 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanP6) / (13 : Rat)) = N3.frac (4512248258791389367256566417677633237756948040092997114817072095795086476795835317812086853032251516900619566771082465920049549) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((6384189399876702770277873845327412739015316913402202622182609789571927502631772560792751309296053627635595089084863177013375829 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (4512248258791389367256566417677633237756948040092997114817072095795086476795835317812086853032251516900619566771082465920049549 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanH0) - ((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanP6) / (13 : Rat))) = N3.frac (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((6384189399876702770277873845327412739015316913402202622182609789571927502631772560792751309296053627635595089084863177013375829 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (4512248258791389367256566417677633237756948040092997114817072095795086476795835317812086853032251516900619566771082465920049549 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (482375712676310653601229862781375533418810312134262308024384229464629896800396732992462285615345277070339949552862137204364064536267383163156277540109 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanH0) + ((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanP6) / (13 : Rat))) = N3.frac (482375712676310653601229862781375533418810312134262308024384229464629896800396732992462285615345277070339949552862137204364064536267383163156277540109) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26939749669 : Int) * 274877906944 - (6734937417 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G016082F04AtanUp - q11EdgeS002G016082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((482375712676310653601229862781375533418810312134262308024384229464629896800396732992462285615345277070339949552862137204364064536267383163156277540109 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanH0) + ((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F04AtanUp - q11EdgeS002G016082F04AtanDown)) = N3.frac (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082F04AtanSeries.lo = N3.frac (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cd7bebaf0e7ffd1
  have hBridge52 : q11EdgeS002G016082F04AtanSeries.hi = N3.frac (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8858df6f0f2d43ea
  have hInt53 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanH0) - ((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanP6) / (13 : Rat))) = q11EdgeS002G016082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanH0) + ((q11EdgeS002G016082F04AtanDown * q11EdgeS002G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F04AtanUp - q11EdgeS002G016082F04AtanDown)) = q11EdgeS002G016082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_234d0d2689e85402 : q11EdgeS002G016082F04AtanShifted.lo = N3.frac (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_caf4dc6e01acad6f : q11EdgeS002G016082F04AtanShifted.hi = N3.frac (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanShifted_exact : atanS q11EdgeS002G016082F04AtanReduced = q11EdgeS002G016082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082F04AtanReduced q11EdgeS002G016082F04AtanRatio q11EdgeS002G016082F04AtanIndex q11EdgeS002G016082F04AtanSeries q11EdgeS002G016082F04AtanShifted
    q11EdgeS002G016082F04AtanIndex_exact q11EdgeS002G016082F04AtanRatio_exact q11EdgeS002G016082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F04AtanSeries.lo = N3.frac (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cd7bebaf0e7ffd1
  have hBridge5 : q11EdgeS002G016082F04AtanSeries.hi = N3.frac (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8858df6f0f2d43ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082F04AtanSeries.lo) = N3.frac (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082F04AtanSeries.hi) = N3.frac (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082F04AtanShifted.lo = N3.frac (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_234d0d2689e85402
  have hBridge17 : q11EdgeS002G016082F04AtanShifted.hi = N3.frac (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_caf4dc6e01acad6f
  have hInt18 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082F04AtanSeries.lo) = q11EdgeS002G016082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082F04AtanSeries.hi) = q11EdgeS002G016082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_25ab8e34f8391f3e : q11EdgeS002G016082F04AtanPositive.lo = N3.frac (580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36a6113a3b0c5d3e : q11EdgeS002G016082F04AtanPositive.hi = N3.frac (580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F04AtanPositive_exact : atanP q11EdgeS002G016082F04AtanMagnitude = q11EdgeS002G016082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082F04AtanMagnitude q11EdgeS002G016082F04AtanReduced q11EdgeS002G016082F04AtanShifted q11EdgeS002G016082F04AtanPositive
    q11EdgeS002G016082F04AtanReduced_exact q11EdgeS002G016082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F04AtanMagnitude = N3.frac (541430951852524270741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (541430951852524270741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528165049121274270740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082F04AtanShifted.lo = N3.frac (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_234d0d2689e85402
  have hBridge24 : q11EdgeS002G016082F04AtanShifted.hi = N3.frac (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_caf4dc6e01acad6f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (482375712694219959767873616564510872045170743860736031151719746469965815308207685051576410446102624559927083808279325736742463160549675747285342663949 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039 : Int) * 100000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F04AtanShifted.hi) = N3.frac (580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (482375712676310653597755431622106163606022755992650530431311379473758289021987587478700069028212483875624642676027303536350587469853649664397839387379 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473 : Int) * 200000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F04AtanShifted.lo) = N3.frac (580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082F04AtanPositive.lo = N3.frac (580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25ab8e34f8391f3e
  have hBridge46 : q11EdgeS002G016082F04AtanPositive.hi = N3.frac (580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36a6113a3b0c5d3e
  have hInt47 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F04AtanShifted.hi) = q11EdgeS002G016082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F04AtanShifted.lo) = q11EdgeS002G016082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082F04AtanValue_exact : atanI q11EdgeS002G016082F04AtanArgument = q11EdgeS002G016082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082F04AtanArgument q11EdgeS002G016082F04AtanMagnitude q11EdgeS002G016082F04AtanPositive q11EdgeS002G016082F04AtanValue
    q11EdgeS002G016082F04AtanMagnitude_exact q11EdgeS002G016082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F04AtanArgument = N3.frac (541430951852524270741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (541430951852524270741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541430951852524270741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F04AtanPositive.lo = N3.frac (580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25ab8e34f8391f3e
  have hBridge10 : q11EdgeS002G016082F04AtanPositive.hi = N3.frac (580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36a6113a3b0c5d3e
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1700174465450 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) ≤ (580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21291126517050886839885891160487791346658106633160379688218465539474117007509849616673445034723479774992915478313483712731688399400041584196314095823803233299595264 rfl
  have hInt13 : (580767536896800002076146563499959430020640267289831277085200705602533459451512285227500106828789571060487435048518362597995244005936651612131425136986194842480312039 : Int) * 1099511627776 < ((1700174465450 : Int)+1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 354294245942841928498212525549002529813720107406218961899523856165453420319243201554050882990102898005173762172230750604376896174514330241716722704176196766700404735 rfl
  have hBridge14 : (rdn q11EdgeS002G016082F04AtanPositive.lo) = N3.frac (1700174465450) 1099511627776 := root129_rdn_cert (1700174465450 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1700174465452 : Int)-1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) < (580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21291128654717410596286618911158130445292636293661851100010785665965542665436110649386794601048074166375294307996384441287480574760700425976335467574585180236546047 rfl
  have hInt17 : (580767536897141594984406444268173290544305475328504260855011850498799377885796442422665604909288733591966332131381066077327135814193187978474191251623840737254408473 : Int) * 1099511627776 ≤ (1700174465452 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 354294243805175404741811797798332190715085577745717490487731536038961994661316940521337533423778303613791383342547849875821103999153671399936701332425414819763453952 rfl
  have hBridge18 : (rup q11EdgeS002G016082F04AtanPositive.hi) = N3.frac (1700174465452) 1099511627776 := root129_rup_cert (1700174465452 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082F04AtanValue.lo = N3.frac (850087232725) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G016082F04AtanValue.hi = N3.frac (425043616363) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700174465450 : Int) * 549755813888 = (850087232725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082F04AtanPositive.lo) = q11EdgeS002G016082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700174465452 : Int) * 274877906944 = (425043616363 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082F04AtanPositive.hi) = q11EdgeS002G016082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082F04 : EV := ⟨⟨((7340406495929 : Rat) / 1099511627776), ((3670203248091 : Rat) / 549755813888)⟩, ⟨((4245703335919 : Rat) / 2199023255552), ((530712916999 : Rat) / 274877906944)⟩, ⟨((850087232725 : Rat) / 549755813888), ((425043616363 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G016082F04AtU_exact : edge q11EdgeS002G016082F04U q11EdgeS002G016082Y = q11EdgeS002G016082F04 := by
  refine q11Edge082_exact q11EdgeS002G016082F04U q11EdgeS002G016082Y q11EdgeS002G016082F04LogArgument q11EdgeS002G016082F04AtanArgument q11EdgeS002G016082F04LogValue q11EdgeS002G016082F04AtanValue q11EdgeS002G016082F04
    q11EdgeS002G016082F04LogArgument_exact q11EdgeS002G016082F04AtanArgument_exact q11EdgeS002G016082F04LogValue_exact q11EdgeS002G016082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F04U = N3.frac (541430951852524270741) (78554548910875045000) := rfl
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
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (541430951852524270741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541430951852524270741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082F04LogValue.lo = N3.frac (4245703335919) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G016082F04LogValue.hi = N3.frac (530712916999) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4245703335919 : Int) * (2199023255552 : Int) = (4245703335919 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.lo) = N3.frac (4245703335919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (530712916999 : Int) * (274877906944 : Int) = (530712916999 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.hi) = N3.frac (530712916999) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082F04AtanValue.lo = N3.frac (850087232725) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G016082F04AtanValue.hi = N3.frac (425043616363) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4245703335919 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046680080367 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.lo) - (1 : Rat)) = N3.frac (2046680080367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (541430951852524270741 : Int) * (2046680080367 : Int) * (172743279884411257352974499840000 : Int) = (1108135944050705681972007946641947 : Int) * 78554548910875045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.lo) - (1 : Rat))) = N3.frac (1108135944050705681972007946641947) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (850087232725 : Int) * (539822749638785179228045312 : Int) = (140964681780091648501953125 : Int) * 15710909782175009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082F04AtanValue.lo) = N3.frac (140964681780091648501953125) (539822749638785179228045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172743279884411257352974499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1108135944050705681972007946641947 : Int) * 539822749638785179228045312 + (140964681780091648501953125 : Int) * 172743279884411257352974499840000) * (172743279884411257352974499840000 : Int) = (1153244642220335009492632946641947 : Int) * 172743279884411257352974499840000 * 539822749638785179228045312 := rfl
  have hBridge57 : ((q11EdgeS002G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F04AtanValue.lo)) = N3.frac (1153244642220335009492632946641947) (172743279884411257352974499840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((530712916999 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255835010055 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.hi) - (1 : Rat)) = N3.frac (255835010055) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4318581997110281433824362496000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (541430951852524270741 : Int) * (255835010055 : Int) * (4318581997110281433824362496000 : Int) = (27703398602255753536431055460151 : Int) * 78554548910875045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.hi) - (1 : Rat))) = N3.frac (27703398602255753536431055460151) (4318581997110281433824362496000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269911374819392589614022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (425043616363 : Int) * (269911374819392589614022656 : Int) = (70482340890128736143046875 : Int) * 15710909782175009 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082F04AtanValue.hi) = N3.frac (70482340890128736143046875) (269911374819392589614022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4318581997110281433824362496000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269911374819392589614022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4318581997110281433824362496000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((27703398602255753536431055460151 : Int) * 269911374819392589614022656 + (70482340890128736143046875 : Int) * 4318581997110281433824362496000) * (4318581997110281433824362496000 : Int) = (28831116056497813314719805460151 : Int) * 4318581997110281433824362496000 * 269911374819392589614022656 := rfl
  have hBridge77 : ((q11EdgeS002G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F04AtanValue.hi)) = N3.frac (28831116056497813314719805460151) (4318581997110281433824362496000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172743279884411257352974499840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7340406495929 : Int) * 172743279884411257352974499840000 ≤ (1153244642220335009492632946641947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17531397776678766548727860559872 rfl
  have hInt80 : (1153244642220335009492632946641947 : Int) * 1099511627776 < ((7340406495929 : Int)+1) * 172743279884411257352974499840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155211882107732490804246639280127 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F04AtanValue.lo))) = N3.frac (7340406495929) 1099511627776 := root129_rdn_cert (7340406495929 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4318581997110281433824362496000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7340406496182 : Int)-1) * 4318581997110281433824362496000 < (28831116056497813314719805460151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54292742633954617295084978175 rfl
  have hInt84 : (28831116056497813314719805460151 : Int) * 1099511627776 ≤ (7340406496182 : Int) * 4318581997110281433824362496000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4264289254476326816529277517824 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F04AtanValue.hi))) = N3.frac (7340406496182) 1099511627776 := root129_rup_cert (7340406496182 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082F04.g.lo = N3.frac (7340406495929) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7340406495929 : Int) * 1099511627776 = (7340406495929 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F04AtanValue.lo))) = q11EdgeS002G016082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082F04.g.hi = N3.frac (3670203248091) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7340406496182 : Int) * 549755813888 = (3670203248091 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F04AtanValue.hi))) = q11EdgeS002G016082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082F04.l.lo = N3.frac (4245703335919) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4245703335919 : Int) * 2199023255552 = (4245703335919 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.lo) = q11EdgeS002G016082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082F04.l.hi = N3.frac (530712916999) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (530712916999 : Int) * 274877906944 = (530712916999 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F04LogValue.hi) = q11EdgeS002G016082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082F04.a.lo = N3.frac (850087232725) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850087232725 : Int) * 549755813888 = (850087232725 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G016082F04AtanValue.lo = q11EdgeS002G016082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082F04.a.hi = N3.frac (425043616363) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425043616363 : Int) * 274877906944 = (425043616363 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G016082F04AtanValue.hi = q11EdgeS002G016082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082F04_exact : edge (q11EdgeS002G016082X + frequencyEdge 4) q11EdgeS002G016082Y = q11EdgeS002G016082F04 := by
  rw [q11EdgeS002G016082F04U_exact]
  exact q11EdgeS002G016082F04AtU_exact

end Li2Lean.P0.Q11Data
end
