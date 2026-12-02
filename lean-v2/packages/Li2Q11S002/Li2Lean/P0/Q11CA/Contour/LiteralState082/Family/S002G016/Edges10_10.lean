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
def q11EdgeS002G016082F01U : Rat := ((305767305119899135741 : Rat) / 78554548910875045000)
def q11EdgeS002G016082F01LogArgument : Rat := ((93669629055560482438811861261438743619081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082F01AtanArgument : Rat := ((305767305119899135741 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082F01U_exact : q11EdgeS002G016082X + frequencyEdge 1 = q11EdgeS002G016082F01U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 2 + (3 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (305767305119899135741 : Int) * 78554548910875045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G016082X + frequencyEdge 1) = N3.frac (305767305119899135741) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082F01U = N3.frac (305767305119899135741) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305767305119899135741 : Int) * 78554548910875045000 = (305767305119899135741 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X + frequencyEdge 1) = q11EdgeS002G016082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082F01LogArgument_exact : q11EdgeS002G016082F01U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082F01LogArgument := by
  have hBridge1 : q11EdgeS002G016082F01U = N3.frac (305767305119899135741) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305767305119899135741 : Int) * (305767305119899135741 : Int) * (6170817154591059718602667603752025000000 : Int) = (93493644880285496229085298761438743619081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082F01U * q11EdgeS002G016082F01U) = N3.frac (93493644880285496229085298761438743619081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01U ^ 2) = (q11EdgeS002G016082F01U * q11EdgeS002G016082F01U) := pow_two q11EdgeS002G016082F01U
  have hBridge8 : (q11EdgeS002G016082F01U ^ 2) = N3.frac (93493644880285496229085298761438743619081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93493644880285496229085298761438743619081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (93669629055560482438811861261438743619081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082F01U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (93669629055560482438811861261438743619081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082F01LogArgument = N3.frac (93669629055560482438811861261438743619081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93669629055560482438811861261438743619081 : Int) * 6170817154591059718602667603752025000000 = (93669629055560482438811861261438743619081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082F01U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082F01AtanArgument_exact : q11EdgeS002G016082F01U / q11EdgeS002G016082Y = q11EdgeS002G016082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G016082F01U = N3.frac (305767305119899135741) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305767305119899135741 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (305767305119899135741 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082F01U / q11EdgeS002G016082Y) = N3.frac (305767305119899135741) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082F01AtanArgument = N3.frac (305767305119899135741) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305767305119899135741 : Int) * 13265902731250000000 = (305767305119899135741 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082F01U / q11EdgeS002G016082Y) = q11EdgeS002G016082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082F01LogK : Int := 4
def q11EdgeS002G016082F01LogDown : Rat := ((521562034127 : Rat) / 549755813888)
def q11EdgeS002G016082F01LogUp : Rat := ((1043124068255 : Rat) / 1099511627776)
def q11EdgeS002G016082F01LogY : Rat := ((-28193779761 : Rat) / 1071317848015)
theorem q11EdgeS002G016082F01LogK_exact : logRed q11EdgeS002G016082F01LogArgument = q11EdgeS002G016082F01LogK := by
  have hBridge1 : q11EdgeS002G016082F01LogArgument = N3.frac (93669629055560482438811861261438743619081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-61278173666373672863847239294578724679 : Int) * 93669629055560482438811861261438743619081 + (930169157947092056010685648654121212558 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082F01LogArgument.num = (93669629055560482438811861261438743619081 : Int) ∧ q11EdgeS002G016082F01LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (-61278173666373672863847239294578724679) (930169157947092056010685648654121212558) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93669629055560482438811861261438743619081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93669629055560482438811861261438743619081 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93669629055560482438811861261438743619081 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6170817154591059718602667603752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6170817154591059718602667603752025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6170817154591059718602667603752025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98733074473456955497642681660032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93669629055560482438811861261438743619081 : Int) * 1 * (98733074473456955497642681660032400000000 : Int) = (93669629055560482438811861261438743619081 : Int) * 6170817154591059718602667603752025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082F01LogArgument / pow2z (4 : Int)) = N3.frac (93669629055560482438811861261438743619081) (98733074473456955497642681660032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98733074473456955497642681660032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98733074473456955497642681660032399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93669629055560482438811861261438743619081 : Int) * 3 ≤ (4 : Int) * 98733074473456955497642681660032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113923410727146374674135142855813369142757 rfl
  have hBridge42 : (q11EdgeS002G016082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98733074473456955497642681660032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98733074473456955497642681660032399999999 rfl
  have hInt45 : (2 : Int) * 98733074473456955497642681660032400000000 ≤ (93669629055560482438811861261438743619081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83542738219767536321150220464251430857243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G016082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G016082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93669629055560482438811861261438743619081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G016082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G016082F01LogDown_exact : rdn (q11EdgeS002G016082F01LogArgument / pow2z q11EdgeS002G016082F01LogK) = q11EdgeS002G016082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F01LogArgument = N3.frac (93669629055560482438811861261438743619081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98733074473456955497642681660032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93669629055560482438811861261438743619081 : Int) * 1 * (98733074473456955497642681660032400000000 : Int) = (93669629055560482438811861261438743619081 : Int) * 6170817154591059718602667603752025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F01LogArgument / pow2z q11EdgeS002G016082F01LogK) = N3.frac (93669629055560482438811861261438743619081) (98733074473456955497642681660032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98733074473456955497642681660032400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1043124068254 : Int) * 98733074473456955497642681660032400000000 ≤ (93669629055560482438811861261438743619081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75833232463826694937558454876654003193856 rfl
  have hInt18 : (93669629055560482438811861261438743619081 : Int) * 1099511627776 < ((1043124068254 : Int)+1) * 98733074473456955497642681660032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22899842009630260560084226783378396806143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082F01LogArgument / pow2z q11EdgeS002G016082F01LogK)) = N3.frac (1043124068254) 1099511627776 := root129_rdn_cert (1043124068254 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F01LogDown = N3.frac (521562034127) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043124068254 : Int) * 549755813888 = (521562034127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082F01LogArgument / pow2z q11EdgeS002G016082F01LogK)) = q11EdgeS002G016082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F01LogUp_exact : rup (q11EdgeS002G016082F01LogArgument / pow2z q11EdgeS002G016082F01LogK) = q11EdgeS002G016082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F01LogArgument = N3.frac (93669629055560482438811861261438743619081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98733074473456955497642681660032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93669629055560482438811861261438743619081 : Int) * 1 * (98733074473456955497642681660032400000000 : Int) = (93669629055560482438811861261438743619081 : Int) * 6170817154591059718602667603752025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F01LogArgument / pow2z q11EdgeS002G016082F01LogK) = N3.frac (93669629055560482438811861261438743619081) (98733074473456955497642681660032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98733074473456955497642681660032400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1043124068255 : Int)-1) * 98733074473456955497642681660032400000000 < (93669629055560482438811861261438743619081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75833232463826694937558454876654003193855 rfl
  have hInt18 : (93669629055560482438811861261438743619081 : Int) * 1099511627776 ≤ (1043124068255 : Int) * 98733074473456955497642681660032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22899842009630260560084226783378396806144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082F01LogArgument / pow2z q11EdgeS002G016082F01LogK)) = N3.frac (1043124068255) 1099511627776 := root129_rup_cert (1043124068255 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F01LogUp = N3.frac (1043124068255) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043124068255 : Int) * 1099511627776 = (1043124068255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082F01LogArgument / pow2z q11EdgeS002G016082F01LogK)) = q11EdgeS002G016082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F01LogY_exact : logCoordinate q11EdgeS002G016082F01LogDown = q11EdgeS002G016082F01LogY := by
  have hBridge1 : q11EdgeS002G016082F01LogDown = N3.frac (521562034127) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((521562034127 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-28193779761 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082F01LogDown - (1 : Rat)) = N3.frac (-28193779761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((521562034127 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1071317848015 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082F01LogDown + (1 : Rat)) = N3.frac (1071317848015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28193779761 : Int) * 549755813888 * (1071317848015 : Int) = (-28193779761 : Int) * 549755813888 * (1071317848015 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082F01LogDown - (1 : Rat)) / (q11EdgeS002G016082F01LogDown + (1 : Rat))) = N3.frac (-28193779761) (1071317848015) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082F01LogDown = ((q11EdgeS002G016082F01LogDown - (1 : Rat)) / (q11EdgeS002G016082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082F01LogDown = N3.frac (-28193779761) (1071317848015) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt23 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28193779761 : Int) * 1071317848015 = (-28193779761 : Int) * 1071317848015 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082F01LogDown = q11EdgeS002G016082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082F01LogH0 : Rat := ((21911715432515274285211785332022001417541012774721364432990701231364115365961277076656860748125050985165444118131166191876 : Rat) / 21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875)
def q11EdgeS002G016082F01LogH1 : Rat := ((19095011719272034831599740555066864307111066315933537231885801336444804880883337689708828454212843 : Rat) / 57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625)
def q11EdgeS002G016082F01LogH2 : Rat := ((3327726540568536745350971870431702440219790866659401990729623136919266336 : Rat) / 16630401209550166404838535723770134510087519965502020217661861994575296875)
def q11EdgeS002G016082F01LogH3 : Rat := ((14497731709013759835514415324249924870751348935287 : Rat) / 101429453663216973984506042406505252181203799898125)
def q11EdgeS002G016082F01LogH4 : Rat := ((12632095249185302992796564 : Rat) / 113624471216073573304582275)
def q11EdgeS002G016082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F01LogP1 : Rat := ((794889217211773217121 : Rat) / 1147721931475490639440225)
def q11EdgeS002G016082F01LogP2 : Rat := ((631848867639545582522613264003778207528641 : Rat) / 1317265631989830830967610940344224054301348050625)
def q11EdgeS002G016082F01LogP3 : Rat := ((502249851794143693761496419631115346074291565671388087319062561 : Rat) / 1511854655413651491348957793070012228189774542318365474332896544961390625)
def q11EdgeS002G016082F01LogP4 : Rat := ((399232991537375992832554937604107020742081963377819758765363167840577479532835306881 : Rat) / 1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625)
def q11EdgeS002G016082F01LogP5 : Rat := ((317346000128259284175978288178354082300271454464151197384117409534057310571207962163722867269844678309601 : Rat) / 1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625)
def q11EdgeS002G016082F01LogP6 : Rat := ((252254913627239305359266618934675722423392821969852389701748692135193973839285314064141048071663799773145104028022531831878721 : Rat) / 2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625)
theorem q11EdgeS002G016082F01LogH6_exact : hsum (q11EdgeS002G016082F01LogY ^ 2) 6 0 = q11EdgeS002G016082F01LogH6 := by
  have hBridge1 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt2 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge6 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge8 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082F01LogH5_exact : hsum (q11EdgeS002G016082F01LogY ^ 2) 5 1 = q11EdgeS002G016082F01LogH5 := by
  have hBridge1 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt2 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge6 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge8 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (794889217211773217121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1147721931475490639440225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH6)) = q11EdgeS002G016082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 5 0 q11EdgeS002G016082F01LogH6 q11EdgeS002G016082F01LogH5 q11EdgeS002G016082F01LogH6_exact hBridge32
theorem q11EdgeS002G016082F01LogH4_exact : hsum (q11EdgeS002G016082F01LogY ^ 2) 4 2 = q11EdgeS002G016082F01LogH4 := by
  have hBridge1 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt2 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge6 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge8 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F01LogH4 = N3.frac (12632095249185302992796564) (113624471216073573304582275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12624941246230397033842475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (794889217211773217121 : Int) * (1 : Int) * (12624941246230397033842475 : Int) = (794889217211773217121 : Int) * 1147721931475490639440225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH5) = N3.frac (794889217211773217121) (12624941246230397033842475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12624941246230397033842475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113624471216073573304582275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12624941246230397033842475 + (794889217211773217121 : Int) * 9) * (113624471216073573304582275 : Int) = (12632095249185302992796564 : Int) * 9 * 12624941246230397033842475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH5)) = N3.frac (12632095249185302992796564) (113624471216073573304582275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113624471216073573304582275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113624471216073573304582275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12632095249185302992796564 : Int) * 113624471216073573304582275 = (12632095249185302992796564 : Int) * 113624471216073573304582275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH5)) = q11EdgeS002G016082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 4 1 q11EdgeS002G016082F01LogH5 q11EdgeS002G016082F01LogH4 q11EdgeS002G016082F01LogH5_exact hBridge32
theorem q11EdgeS002G016082F01LogH3_exact : hsum (q11EdgeS002G016082F01LogY ^ 2) 3 3 = q11EdgeS002G016082F01LogH3 := by
  have hBridge1 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt2 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge6 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge8 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F01LogH3 = N3.frac (14497731709013759835514415324249924870751348935287) (101429453663216973984506042406505252181203799898125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F01LogH4 = N3.frac (12632095249185302992796564) (113624471216073573304582275) := rfl
  have hInt19 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113624471216073573304582275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14489921951888139140643720343786464597314828556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (794889217211773217121 : Int) * (12632095249185302992796564 : Int) * (14489921951888139140643720343786464597314828556875 : Int) = (1115679589374384981527854351922896205217196916 : Int) * 1147721931475490639440225 * 113624471216073573304582275 := rfl
  have hBridge23 : ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH4) = N3.frac (1115679589374384981527854351922896205217196916) (14489921951888139140643720343786464597314828556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14489921951888139140643720343786464597314828556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101429453663216973984506042406505252181203799898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14489921951888139140643720343786464597314828556875 + (1115679589374384981527854351922896205217196916 : Int) * 7) * (101429453663216973984506042406505252181203799898125 : Int) = (14497731709013759835514415324249924870751348935287 : Int) * 7 * 14489921951888139140643720343786464597314828556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH4)) = N3.frac (14497731709013759835514415324249924870751348935287) (101429453663216973984506042406505252181203799898125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101429453663216973984506042406505252181203799898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101429453663216973984506042406505252181203799898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14497731709013759835514415324249924870751348935287 : Int) * 101429453663216973984506042406505252181203799898125 = (14497731709013759835514415324249924870751348935287 : Int) * 101429453663216973984506042406505252181203799898125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH4)) = q11EdgeS002G016082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 3 2 q11EdgeS002G016082F01LogH4 q11EdgeS002G016082F01LogH3 q11EdgeS002G016082F01LogH4_exact hBridge32
theorem q11EdgeS002G016082F01LogH2_exact : hsum (q11EdgeS002G016082F01LogY ^ 2) 2 4 = q11EdgeS002G016082F01LogH2 := by
  have hBridge1 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt2 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge6 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge8 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F01LogH2 = N3.frac (3327726540568536745350971870431702440219790866659401990729623136919266336) (16630401209550166404838535723770134510087519965502020217661861994575296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F01LogH3 = N3.frac (14497731709013759835514415324249924870751348935287) (101429453663216973984506042406505252181203799898125) := rfl
  have hInt19 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101429453663216973984506042406505252181203799898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16630401209550166404838535723770134510087519965502020217661861994575296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (794889217211773217121 : Int) * (14497731709013759835514415324249924870751348935287 : Int) * (16630401209550166404838535723770134510087519965502020217661861994575296875 : Int) = (1646298658503464383264725677675538202286873558997947197250738004206961 : Int) * 1147721931475490639440225 * 101429453663216973984506042406505252181203799898125 := rfl
  have hBridge23 : ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH3) = N3.frac (1646298658503464383264725677675538202286873558997947197250738004206961) (16630401209550166404838535723770134510087519965502020217661861994575296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16630401209550166404838535723770134510087519965502020217661861994575296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16630401209550166404838535723770134510087519965502020217661861994575296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16630401209550166404838535723770134510087519965502020217661861994575296875 + (1646298658503464383264725677675538202286873558997947197250738004206961 : Int) * 5) * (16630401209550166404838535723770134510087519965502020217661861994575296875 : Int) = (3327726540568536745350971870431702440219790866659401990729623136919266336 : Int) * 5 * 16630401209550166404838535723770134510087519965502020217661861994575296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH3)) = N3.frac (3327726540568536745350971870431702440219790866659401990729623136919266336) (16630401209550166404838535723770134510087519965502020217661861994575296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16630401209550166404838535723770134510087519965502020217661861994575296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16630401209550166404838535723770134510087519965502020217661861994575296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3327726540568536745350971870431702440219790866659401990729623136919266336 : Int) * 16630401209550166404838535723770134510087519965502020217661861994575296875 = (3327726540568536745350971870431702440219790866659401990729623136919266336 : Int) * 16630401209550166404838535723770134510087519965502020217661861994575296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH3)) = q11EdgeS002G016082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 2 3 q11EdgeS002G016082F01LogH3 q11EdgeS002G016082F01LogH2 q11EdgeS002G016082F01LogH3_exact hBridge32
theorem q11EdgeS002G016082F01LogH1_exact : hsum (q11EdgeS002G016082F01LogY ^ 2) 1 5 = q11EdgeS002G016082F01LogH1 := by
  have hBridge1 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt2 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge6 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge8 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F01LogH1 = N3.frac (19095011719272034831599740555066864307111066315933537231885801336444804880883337689708828454212843) (57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F01LogH2 = N3.frac (3327726540568536745350971870431702440219790866659401990729623136919266336) (16630401209550166404838535723770134510087519965502020217661861994575296875) := rfl
  have hInt19 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16630401209550166404838535723770134510087519965502020217661861994575296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19087076197437252732809111862965171428737220530121206307641004579369555950323881266270363191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (794889217211773217121 : Int) * (3327726540568536745350971870431702440219790866659401990729623136919266336 : Int) * (19087076197437252732809111862965171428737220530121206307641004579369555950323881266270363191796875 : Int) = (2645173944927366263542897367230959457948595270776974748265585691749643519818807812821754138656 : Int) * 1147721931475490639440225 * 16630401209550166404838535723770134510087519965502020217661861994575296875 := rfl
  have hBridge23 : ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH2) = N3.frac (2645173944927366263542897367230959457948595270776974748265585691749643519818807812821754138656) (19087076197437252732809111862965171428737220530121206307641004579369555950323881266270363191796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19087076197437252732809111862965171428737220530121206307641004579369555950323881266270363191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19087076197437252732809111862965171428737220530121206307641004579369555950323881266270363191796875 + (2645173944927366263542897367230959457948595270776974748265585691749643519818807812821754138656 : Int) * 3) * (57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625 : Int) = (19095011719272034831599740555066864307111066315933537231885801336444804880883337689708828454212843 : Int) * 3 * 19087076197437252732809111862965171428737220530121206307641004579369555950323881266270363191796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH2)) = N3.frac (19095011719272034831599740555066864307111066315933537231885801336444804880883337689708828454212843) (57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19095011719272034831599740555066864307111066315933537231885801336444804880883337689708828454212843 : Int) * 57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625 = (19095011719272034831599740555066864307111066315933537231885801336444804880883337689708828454212843 : Int) * 57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH2)) = q11EdgeS002G016082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 1 4 q11EdgeS002G016082F01LogH2 q11EdgeS002G016082F01LogH1 q11EdgeS002G016082F01LogH2_exact hBridge32
theorem q11EdgeS002G016082F01LogH0_exact : hsum (q11EdgeS002G016082F01LogY ^ 2) 0 6 = q11EdgeS002G016082F01LogH0 := by
  have hBridge1 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt2 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge6 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge8 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F01LogH0 = N3.frac (21911715432515274285211785332022001417541012774721364432990701231364115365961277076656860748125050985165444118131166191876) (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F01LogH1 = N3.frac (19095011719272034831599740555066864307111066315933537231885801336444804880883337689708828454212843) (57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625) := rfl
  have hInt19 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (794889217211773217121 : Int) * (19095011719272034831599740555066864307111066315933537231885801336444804880883337689708828454212843 : Int) * (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 : Int) = (5059472972727261213346826919892030560020069049163320368493358206585951215394377399597009074263479126372830069261895001 : Int) * 1147721931475490639440225 * 57261228592311758198427335588895514286211661590363618922923013738108667850971643798811089575390625 := rfl
  have hBridge23 : ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH1) = N3.frac (5059472972727261213346826919892030560020069049163320368493358206585951215394377399597009074263479126372830069261895001) (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 + (5059472972727261213346826919892030560020069049163320368493358206585951215394377399597009074263479126372830069261895001 : Int) * 1) * (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 : Int) = (21911715432515274285211785332022001417541012774721364432990701231364115365961277076656860748125050985165444118131166191876 : Int) * 1 * 21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH1)) = N3.frac (21911715432515274285211785332022001417541012774721364432990701231364115365961277076656860748125050985165444118131166191876) (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21911715432515274285211785332022001417541012774721364432990701231364115365961277076656860748125050985165444118131166191876 : Int) * 21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 = (21911715432515274285211785332022001417541012774721364432990701231364115365961277076656860748125050985165444118131166191876 : Int) * 21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F01LogY ^ 2) * q11EdgeS002G016082F01LogH1)) = q11EdgeS002G016082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 0 5 q11EdgeS002G016082F01LogH1 q11EdgeS002G016082F01LogH0 q11EdgeS002G016082F01LogH1_exact hBridge32
theorem q11EdgeS002G016082F01LogP0_exact : (q11EdgeS002G016082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F01LogP0 := by
  have hBridge1 : q11EdgeS002G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082F01LogP1_exact : (q11EdgeS002G016082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F01LogP1 := by
  have hBridge1 : q11EdgeS002G016082F01LogP1 = N3.frac (794889217211773217121) (1147721931475490639440225) := rfl
  have hBridge2 : q11EdgeS002G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt4 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge8 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge10 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (794889217211773217121 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1 * 1147721931475490639440225 := rfl
  have hBridge15 : (q11EdgeS002G016082F01LogP0 * (q11EdgeS002G016082F01LogY ^ 2)) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (794889217211773217121 : Int) * 1147721931475490639440225 = (794889217211773217121 : Int) * 1147721931475490639440225 := rfl
  have hBridge19 : (q11EdgeS002G016082F01LogP0 * (q11EdgeS002G016082F01LogY ^ 2)) = q11EdgeS002G016082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 0 q11EdgeS002G016082F01LogP0 q11EdgeS002G016082F01LogP1 q11EdgeS002G016082F01LogP0_exact hBridge19
theorem q11EdgeS002G016082F01LogP2_exact : (q11EdgeS002G016082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F01LogP2 := by
  have hBridge1 : q11EdgeS002G016082F01LogP2 = N3.frac (631848867639545582522613264003778207528641) (1317265631989830830967610940344224054301348050625) := rfl
  have hBridge2 : q11EdgeS002G016082F01LogP1 = N3.frac (794889217211773217121) (1147721931475490639440225) := rfl
  have hBridge3 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt4 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge8 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge10 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge9.trans hBridge8
  have hInt11 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1317265631989830830967610940344224054301348050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (794889217211773217121 : Int) * (794889217211773217121 : Int) * (1317265631989830830967610940344224054301348050625 : Int) = (631848867639545582522613264003778207528641 : Int) * 1147721931475490639440225 * 1147721931475490639440225 := rfl
  have hBridge15 : (q11EdgeS002G016082F01LogP1 * (q11EdgeS002G016082F01LogY ^ 2)) = N3.frac (631848867639545582522613264003778207528641) (1317265631989830830967610940344224054301348050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1317265631989830830967610940344224054301348050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1317265631989830830967610940344224054301348050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (631848867639545582522613264003778207528641 : Int) * 1317265631989830830967610940344224054301348050625 = (631848867639545582522613264003778207528641 : Int) * 1317265631989830830967610940344224054301348050625 := rfl
  have hBridge19 : (q11EdgeS002G016082F01LogP1 * (q11EdgeS002G016082F01LogY ^ 2)) = q11EdgeS002G016082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 1 q11EdgeS002G016082F01LogP1 q11EdgeS002G016082F01LogP2 q11EdgeS002G016082F01LogP1_exact hBridge19
theorem q11EdgeS002G016082F01LogP3_exact : (q11EdgeS002G016082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F01LogP3 := by
  have hBridge1 : q11EdgeS002G016082F01LogP3 = N3.frac (502249851794143693761496419631115346074291565671388087319062561) (1511854655413651491348957793070012228189774542318365474332896544961390625) := rfl
  have hBridge2 : q11EdgeS002G016082F01LogP2 = N3.frac (631848867639545582522613264003778207528641) (1317265631989830830967610940344224054301348050625) := rfl
  have hBridge3 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt4 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge8 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge10 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge9.trans hBridge8
  have hInt11 : (1317265631989830830967610940344224054301348050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1511854655413651491348957793070012228189774542318365474332896544961390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (631848867639545582522613264003778207528641 : Int) * (794889217211773217121 : Int) * (1511854655413651491348957793070012228189774542318365474332896544961390625 : Int) = (502249851794143693761496419631115346074291565671388087319062561 : Int) * 1317265631989830830967610940344224054301348050625 * 1147721931475490639440225 := rfl
  have hBridge15 : (q11EdgeS002G016082F01LogP2 * (q11EdgeS002G016082F01LogY ^ 2)) = N3.frac (502249851794143693761496419631115346074291565671388087319062561) (1511854655413651491348957793070012228189774542318365474332896544961390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1511854655413651491348957793070012228189774542318365474332896544961390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1511854655413651491348957793070012228189774542318365474332896544961390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (502249851794143693761496419631115346074291565671388087319062561 : Int) * 1511854655413651491348957793070012228189774542318365474332896544961390625 = (502249851794143693761496419631115346074291565671388087319062561 : Int) * 1511854655413651491348957793070012228189774542318365474332896544961390625 := rfl
  have hBridge19 : (q11EdgeS002G016082F01LogP2 * (q11EdgeS002G016082F01LogY ^ 2)) = q11EdgeS002G016082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 2 q11EdgeS002G016082F01LogP2 q11EdgeS002G016082F01LogP3 q11EdgeS002G016082F01LogP2_exact hBridge19
theorem q11EdgeS002G016082F01LogP4_exact : (q11EdgeS002G016082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F01LogP4 := by
  have hBridge1 : q11EdgeS002G016082F01LogP4 = N3.frac (399232991537375992832554937604107020742081963377819758765363167840577479532835306881) (1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625) := rfl
  have hBridge2 : q11EdgeS002G016082F01LogP3 = N3.frac (502249851794143693761496419631115346074291565671388087319062561) (1511854655413651491348957793070012228189774542318365474332896544961390625) := rfl
  have hBridge3 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt4 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge8 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge10 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge9.trans hBridge8
  have hInt11 : (1511854655413651491348957793070012228189774542318365474332896544961390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (502249851794143693761496419631115346074291565671388087319062561 : Int) * (794889217211773217121 : Int) * (1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625 : Int) = (399232991537375992832554937604107020742081963377819758765363167840577479532835306881 : Int) * 1511854655413651491348957793070012228189774542318365474332896544961390625 * 1147721931475490639440225 := rfl
  have hBridge15 : (q11EdgeS002G016082F01LogP3 * (q11EdgeS002G016082F01LogY ^ 2)) = N3.frac (399232991537375992832554937604107020742081963377819758765363167840577479532835306881) (1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (399232991537375992832554937604107020742081963377819758765363167840577479532835306881 : Int) * 1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625 = (399232991537375992832554937604107020742081963377819758765363167840577479532835306881 : Int) * 1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625 := rfl
  have hBridge19 : (q11EdgeS002G016082F01LogP3 * (q11EdgeS002G016082F01LogY ^ 2)) = q11EdgeS002G016082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 3 q11EdgeS002G016082F01LogP3 q11EdgeS002G016082F01LogP4 q11EdgeS002G016082F01LogP3_exact hBridge19
theorem q11EdgeS002G016082F01LogP5_exact : (q11EdgeS002G016082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F01LogP5 := by
  have hBridge1 : q11EdgeS002G016082F01LogP5 = N3.frac (317346000128259284175978288178354082300271454464151197384117409534057310571207962163722867269844678309601) (1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625) := rfl
  have hBridge2 : q11EdgeS002G016082F01LogP4 = N3.frac (399232991537375992832554937604107020742081963377819758765363167840577479532835306881) (1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625) := rfl
  have hBridge3 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt4 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge8 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge10 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge9.trans hBridge8
  have hInt11 : (1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399232991537375992832554937604107020742081963377819758765363167840577479532835306881 : Int) * (794889217211773217121 : Int) * (1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625 : Int) = (317346000128259284175978288178354082300271454464151197384117409534057310571207962163722867269844678309601 : Int) * 1735188745221568430255373805724106493521565502738291482512818598124505086393080115115487562890625 * 1147721931475490639440225 := rfl
  have hBridge15 : (q11EdgeS002G016082F01LogP4 * (q11EdgeS002G016082F01LogY ^ 2)) = N3.frac (317346000128259284175978288178354082300271454464151197384117409534057310571207962163722867269844678309601) (1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317346000128259284175978288178354082300271454464151197384117409534057310571207962163722867269844678309601 : Int) * 1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625 = (317346000128259284175978288178354082300271454464151197384117409534057310571207962163722867269844678309601 : Int) * 1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625 := rfl
  have hBridge19 : (q11EdgeS002G016082F01LogP4 * (q11EdgeS002G016082F01LogY ^ 2)) = q11EdgeS002G016082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 4 q11EdgeS002G016082F01LogP4 q11EdgeS002G016082F01LogP5 q11EdgeS002G016082F01LogP4_exact hBridge19
theorem q11EdgeS002G016082F01LogP6_exact : (q11EdgeS002G016082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F01LogP6 := by
  have hBridge1 : q11EdgeS002G016082F01LogP6 = N3.frac (252254913627239305359266618934675722423392821969852389701748692135193973839285314064141048071663799773145104028022531831878721) (2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625) := rfl
  have hBridge2 : q11EdgeS002G016082F01LogP5 = N3.frac (317346000128259284175978288178354082300271454464151197384117409534057310571207962163722867269844678309601) (1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625) := rfl
  have hBridge3 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hInt4 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge8 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge10 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge9.trans hBridge8
  have hInt11 : (1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317346000128259284175978288178354082300271454464151197384117409534057310571207962163722867269844678309601 : Int) * (794889217211773217121 : Int) * (2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625 : Int) = (252254913627239305359266618934675722423392821969852389701748692135193973839285314064141048071663799773145104028022531831878721 : Int) * 1991514178140231547636221682282009944270999336879291010238382533923411764976898427205205794459162500549006480732900390625 * 1147721931475490639440225 := rfl
  have hBridge15 : (q11EdgeS002G016082F01LogP5 * (q11EdgeS002G016082F01LogY ^ 2)) = N3.frac (252254913627239305359266618934675722423392821969852389701748692135193973839285314064141048071663799773145104028022531831878721) (2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252254913627239305359266618934675722423392821969852389701748692135193973839285314064141048071663799773145104028022531831878721 : Int) * 2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625 = (252254913627239305359266618934675722423392821969852389701748692135193973839285314064141048071663799773145104028022531831878721 : Int) * 2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625 := rfl
  have hBridge19 : (q11EdgeS002G016082F01LogP5 * (q11EdgeS002G016082F01LogY ^ 2)) = q11EdgeS002G016082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01LogY ^ 2) 5 q11EdgeS002G016082F01LogP5 q11EdgeS002G016082F01LogP6 q11EdgeS002G016082F01LogP5_exact hBridge19
def q11EdgeS002G016082F01LogPositive : QI := ⟨((747652166823 : Rat) / 274877906944), ((1495304333647 : Rat) / 549755813888)⟩
theorem q11EdgeS002G016082F01LogPositive_exact : logPos q11EdgeS002G016082F01LogArgument q11EdgeS002G016082F01LogK = q11EdgeS002G016082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082F01LogArgument q11EdgeS002G016082F01LogK q11EdgeS002G016082F01LogDown q11EdgeS002G016082F01LogUp q11EdgeS002G016082F01LogY q11EdgeS002G016082F01LogH0 q11EdgeS002G016082F01LogP6 q11EdgeS002G016082F01LogPositive
    q11EdgeS002G016082F01LogDown_exact q11EdgeS002G016082F01LogUp_exact q11EdgeS002G016082F01LogY_exact q11EdgeS002G016082F01LogH0_exact q11EdgeS002G016082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F01LogDown = N3.frac (521562034127) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G016082F01LogUp = N3.frac (1043124068255) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082F01LogY = N3.frac (-28193779761) (1071317848015) := rfl
  have hBridge7 : q11EdgeS002G016082F01LogH0 = N3.frac (21911715432515274285211785332022001417541012774721364432990701231364115365961277076656860748125050985165444118131166191876) (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875) := rfl
  have hBridge8 : q11EdgeS002G016082F01LogP6 = N3.frac (252254913627239305359266618934675722423392821969852389701748692135193973839285314064141048071663799773145104028022531831878721) (2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (521562034127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521562034126 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1071317848015 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071317848014 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28193779761 : Int) * 1 < (0 : Int) * 1071317848015 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28193779760 rfl
  have hBridge16 : q11EdgeS002G016082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082F01LogY) = N3.frac (28193779761) (1071317848015) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28193779761) (1071317848015))
  have hInt18 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28193779761 : Int) * (21911715432515274285211785332022001417541012774721364432990701231364115365961277076656860748125050985165444118131166191876 : Int) * (23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 : Int) = (-617774079090040501465767774892638568772581116355381656965158473078031374226508161953561446102283381162650609614342966523841011421636 : Int) * 1071317848015 * 21906655959542547023998438505102109386980992705672201112622207873157529414745882699257263739050787506039071288061904296875 := rfl
  have hBridge22 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0) = N3.frac (-617774079090040501465767774892638568772581116355381656965158473078031374226508161953561446102283381162650609614342966523841011421636) (23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-617774079090040501465767774892638568772581116355381656965158473078031374226508161953561446102283381162650609614342966523841011421636 : Int) * (23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 : Int) = (-1235548158180081002931535549785277137545162232710763313930316946156062748453016323907122892204566762325301219228685933047682022843272 : Int) * 1 * 23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) = N3.frac (-1235548158180081002931535549785277137545162232710763313930316946156062748453016323907122892204566762325301219228685933047682022843272) (23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2448716025169656194823250462315470004486349006364656144178253030709884612834832661641763942159573308602448953799032589390728591481321011238766444241943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28193779761 : Int) * (252254913627239305359266618934675722423392821969852389701748692135193973839285314064141048071663799773145104028022531831878721 : Int) * (2448716025169656194823250462315470004486349006364656144178253030709884612834832661641763942159573308602448953799032589390728591481321011238766444241943359375 : Int) = (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681 : Int) * 1071317848015 * 2285704499095930890658335693998066360111997322911189083759748203554141095371278221448238925295912483223195835854948485701793669917271933837890625 := rfl
  have hBridge32 : ((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) = N3.frac (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681) (2448716025169656194823250462315470004486349006364656144178253030709884612834832661641763942159573308602448953799032589390728591481321011238766444241943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1071317848015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28193779761 : Int) * (-28193779761 : Int) * (1147721931475490639440225 : Int) = (794889217211773217121 : Int) * 1071317848015 * 1071317848015 := rfl
  have hBridge37 : (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) = N3.frac (794889217211773217121) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082F01LogY ^ 2) = (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogY) := pow_two q11EdgeS002G016082F01LogY
  have hBridge39 : (q11EdgeS002G016082F01LogY ^ 2) = N3.frac (794889217211773217121) (1147721931475490639440225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1147721931475490639440225 - (794889217211773217121 : Int) * 1) * (1147721931475490639440225 : Int) = (1146927042258278866223104 : Int) * 1 * 1147721931475490639440225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2)) = N3.frac (1146927042258278866223104) (1147721931475490639440225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2448716025169656194823250462315470004486349006364656144178253030709884612834832661641763942159573308602448953799032589390728591481321011238766444241943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1147721931475490639440225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2447020093506209891692331923144379395421381143370391329606288013432681395004599415841912976707107812567613357270110290785384145591887153726069145600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1146927042258278866223104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681 : Int) * 1147721931475490639440225 * (2447020093506209891692331923144379395421381143370391329606288013432681395004599415841912976707107812567613357270110290785384145591887153726069145600000000000 : Int) = (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681 : Int) * 2448716025169656194823250462315470004486349006364656144178253030709884612834832661641763942159573308602448953799032589390728591481321011238766444241943359375 * (1146927042258278866223104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))) = N3.frac (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681) (2447020093506209891692331923144379395421381143370391329606288013432681395004599415841912976707107812567613357270110290785384145591887153726069145600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2447020093506209891692331923144379395421381143370391329606288013432681395004599415841912976707107812567613357270110290785384145591887153726069145600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1223510046753104945846165961572189697710690571685195664803144006716340697502299707920956488353553906283806678635055145392692072795943576863034572800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681 : Int) * (1223510046753104945846165961572189697710690571685195664803144006716340697502299707920956488353553906283806678635055145392692072795943576863034572800000000000 : Int) = (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681 : Int) * 1 * 2447020093506209891692331923144379395421381143370391329606288013432681395004599415841912976707107812567613357270110290785384145591887153726069145600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2)))) = N3.frac (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681) (1223510046753104945846165961572189697710690571685195664803144006716340697502299707920956488353553906283806678635055145392692072795943576863034572800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G016082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G016082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G016082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1043124068255 : Int) * 549755813888 - (521562034127 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G016082F01LogUp - q11EdgeS002G016082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1043124068254 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (521562034127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1043124068254 : Int) = (1 : Int) * 1099511627776 * (521562034127 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082F01LogUp - q11EdgeS002G016082F01LogDown) / q11EdgeS002G016082F01LogDown) = N3.frac (1) (1043124068254) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1223510046753104945846165961572189697710690571685195664803144006716340697502299707920956488353553906283806678635055145392692072795943576863034572800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2691722102856830880861565115458817334963519257707430462566916814775949534505059357426104274377818593824374692997121319863922560151075869098676060160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1235548158180081002931535549785277137545162232710763313930316946156062748453016323907122892204566762325301219228685933047682022843272 : Int) * 1223510046753104945846165961572189697710690571685195664803144006716340697502299707920956488353553906283806678635055145392692072795943576863034572800000000000 - (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681 : Int) * 23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125) * (2691722102856830880861565115458817334963519257707430462566916814775949534505059357426104274377818593824374692997121319863922560151075869098676060160000000000 : Int) = (-141708359462914438562791950666658228979648467161717031976074727983441133076696270226484881351541328605153964607941672783410439424446739492253964976617740127 : Int) * 23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 * 1223510046753104945846165961572189697710690571685195664803144006716340697502299707920956488353553906283806678635055145392692072795943576863034572800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))))) = N3.frac (-141708359462914438562791950666658228979648467161717031976074727983441133076696270226484881351541328605153964607941672783410439424446739492253964976617740127) (2691722102856830880861565115458817334963519257707430462566916814775949534505059357426104274377818593824374692997121319863922560151075869098676060160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2691722102856830880861565115458817334963519257707430462566916814775949534505059357426104274377818593824374692997121319863922560151075869098676060160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-141708359462914438562791950666658228979648467161717031976074727983441133076696270226484881351541328605153964607941672783410439424446739492253964976617740127 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2691722102856830880861565115458817334963519257707430462566916814775949534505059357426104274377818593824374692997121319863922560151075869098676060160000000000) * (131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 : Int) = (357486815738353676741046466745323989597392082443789170965734488648967800842331965118028827281046295964655496141175840939945464256343451960518346362726615074139005181 : Int) * 2691722102856830880861565115458817334963519257707430462566916814775949534505059357426104274377818593824374692997121319863922560151075869098676060160000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))))) + ((q11EdgeS002G016082F01LogK : Rat) * L2.lo)) = N3.frac (357486815738353676741046466745323989597392082443789170965734488648967800842331965118028827281046295964655496141175840939945464256343451960518346362726615074139005181) (131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1223510046753104945846165961572189697710690571685195664803144006716340697502299707920956488353553906283806678635055145392692072795943576863034572800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1235548158180081002931535549785277137545162232710763313930316946156062748453016323907122892204566762325301219228685933047682022843272 : Int) * 1223510046753104945846165961572189697710690571685195664803144006716340697502299707920956488353553906283806678635055145392692072795943576863034572800000000000 + (7112019478436462625741790034723359763958706417006300456930647102629451735439205754366108536972202915640454825261501234813600538736365681 : Int) * 23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125) * (13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000 : Int) = (-708541797314572192657495324807688967131922955044671245073282098743067055331007114874576468578044116429715435226319899772962190966480670295370613030888655653 : Int) * 23468991519782096381581949700006305426297607963149154779982712392369114495699621461449911227777182189760826668835653471431006689453125 * 1223510046753104945846165961572189697710690571685195664803144006716340697502299707920956488353553906283806678635055145392692072795943576863034572800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))))) = N3.frac (-708541797314572192657495324807688967131922955044671245073282098743067055331007114874576468578044116429715435226319899772962190966480670295370613030888655653) (13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1043124068254 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-708541797314572192657495324807688967131922955044671245073282098743067055331007114874576468578044116429715435226319899772962190966480670295370613030888655653 : Int) * 1043124068254 + (1 : Int) * 13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000) * (13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000 : Int) = (-708541797301669978123406948359021522561626111166305092808993485245458373709170408734479264505531208466143441078472678447576750446981784656771137830888655653 : Int) * 13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000 * 1043124068254 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))))) + ((q11EdgeS002G016082F01LogUp - q11EdgeS002G016082F01LogDown) / q11EdgeS002G016082F01LogDown)) = N3.frac (-708541797301669978123406948359021522561626111166305092808993485245458373709170408734479264505531208466143441078472678447576750446981784656771137830888655653) (13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-708541797301669978123406948359021522561626111166305092808993485245458373709170408734479264505531208466143441078472678447576750446981784656771137830888655653 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000) * (131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 : Int) = (357486815738479674931909623454615066159441374699174487506463497826955065499809008855269687954310716098524133518605450874964633597507459179285701228500263144099684099 : Int) * 13458610514284154404307825577294086674817596288537152312834584073879747672525296787130521371889092969121873464985606599319612800755379345493380300800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))))) + ((q11EdgeS002G016082F01LogUp - q11EdgeS002G016082F01LogDown) / q11EdgeS002G016082F01LogDown)) + ((q11EdgeS002G016082F01LogK : Rat) * L2.hi)) = N3.frac (357486815738479674931909623454615066159441374699174487506463497826955065499809008855269687954310716098524133518605450874964633597507459179285701228500263144099684099) (131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2990608667292 : Int) * 131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 ≤ (357486815738353676741046466745323989597392082443789170965734488648967800842331965118028827281046295964655496141175840939945464256343451960518346362726615074139005181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23787634386081861388040000756572990810154498147741158530829278081013551739537058799359764605100988463362348323659108670872838224271357434578209845156508254607507456 rfl
  have hInt115 : (357486815738353676741046466745323989597392082443789170965734488648967800842331965118028827281046295964655496141175840939945464256343451960518346362726615074139005181 : Int) * 1099511627776 < ((2990608667292 : Int)+1) * 131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107644108917474333966528608396689574373611090607504469524195957015468359124967792637461733167253435063218447232840955775607755533105393986255582154843491745392492543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))))) + ((q11EdgeS002G016082F01LogK : Rat) * L2.lo))) = N3.frac (2990608667292) 1099511627776 := root129_rdn_cert (2990608667292 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2990608667294 : Int)-1) * 131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 < (357486815738479674931909623454615066159441374699174487506463497826955065499809008855269687954310716098524133518605450874964633597507459179285701228500263144099684099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30892367015306229931878605333569619693848601178465813468225113924831089761077357202724131887399875949487655280827512291023304156803490730362196813383313698873933823 rfl
  have hInt119 : (357486815738479674931909623454615066159441374699174487506463497826955065499809008855269687954310716098524133518605450874964633597507459179285701228500263144099684099 : Int) * 1099511627776 ≤ (2990608667294 : Int) * 131431743303556195354568609153262565183765588755245628055025235096481910864504851436821497772354423526580795556500064446480593757376751420833792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100539376288249965422690003819692945489916987576779814586800121171650821103427494234097365884954547577093140275672552155457289600573260690471595186616686301126066176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))))) + ((q11EdgeS002G016082F01LogUp - q11EdgeS002G016082F01LogDown) / q11EdgeS002G016082F01LogDown)) + ((q11EdgeS002G016082F01LogK : Rat) * L2.hi))) = N3.frac (2990608667294) 1099511627776 := root129_rup_cert (2990608667294 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082F01LogPositive.lo = N3.frac (747652166823) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G016082F01LogPositive.hi = N3.frac (1495304333647) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2990608667292 : Int) * 274877906944 = (747652166823 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))))) + ((q11EdgeS002G016082F01LogK : Rat) * L2.lo))) = q11EdgeS002G016082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2990608667294 : Int) * 549755813888 = (1495304333647 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082F01LogY * q11EdgeS002G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F01LogY) * q11EdgeS002G016082F01LogP6) / ((1 : Rat) - (q11EdgeS002G016082F01LogY ^ 2))))) + ((q11EdgeS002G016082F01LogUp - q11EdgeS002G016082F01LogDown) / q11EdgeS002G016082F01LogDown)) + ((q11EdgeS002G016082F01LogK : Rat) * L2.hi))) = q11EdgeS002G016082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082F01LogValue : QI := ⟨((747652166823 : Rat) / 274877906944), ((1495304333647 : Rat) / 549755813888)⟩
theorem q11EdgeS002G016082F01LogValue_exact : logI q11EdgeS002G016082F01LogArgument = q11EdgeS002G016082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082F01LogArgument q11EdgeS002G016082F01LogK q11EdgeS002G016082F01LogPositive q11EdgeS002G016082F01LogValue q11EdgeS002G016082F01LogK_exact q11EdgeS002G016082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F01LogArgument = N3.frac (93669629055560482438811861261438743619081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (93669629055560482438811861261438743619081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93669629055560482438811861261438743619080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F01LogPositive.lo = N3.frac (747652166823) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G016082F01LogPositive.hi = N3.frac (1495304333647) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G016082F01LogValue.lo = N3.frac (747652166823) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G016082F01LogValue.hi = N3.frac (1495304333647) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747652166823 : Int) * 274877906944 = (747652166823 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G016082F01LogPositive.lo = q11EdgeS002G016082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1495304333647 : Int) * 549755813888 = (1495304333647 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G016082F01LogPositive.hi = q11EdgeS002G016082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082F01AtanMagnitude : Rat := ((305767305119899135741 : Rat) / 13265902731250000000)
def q11EdgeS002G016082F01AtanReduced : Rat := ((13265902731250000000 : Rat) / 305767305119899135741)
def q11EdgeS002G016082F01AtanRatio : Rat := ((13265902731250000000 : Rat) / 305767305119899135741)
def q11EdgeS002G016082F01AtanDown : Rat := ((11925747179 : Rat) / 274877906944)
def q11EdgeS002G016082F01AtanUp : Rat := ((47702988717 : Rat) / 1099511627776)
def q11EdgeS002G016082F01AtanIndex : Nat := 0
theorem q11EdgeS002G016082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082F01AtanArgument = q11EdgeS002G016082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082F01AtanArgument = N3.frac (305767305119899135741) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (305767305119899135741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305767305119899135741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082F01AtanMagnitude = N3.frac (305767305119899135741) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305767305119899135741 : Int) * 13265902731250000000 = (305767305119899135741 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082F01AtanArgument = q11EdgeS002G016082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082F01AtanMagnitude = q11EdgeS002G016082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G016082F01AtanMagnitude = N3.frac (305767305119899135741) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (305767305119899135741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292501402388649135740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (305767305119899135741 : Int) = (13265902731250000000 : Int) * 1 * (305767305119899135741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082F01AtanMagnitude) = N3.frac (13265902731250000000) (305767305119899135741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082F01AtanReduced = N3.frac (13265902731250000000) (305767305119899135741) := rfl
  have hInt14 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 305767305119899135741 = (13265902731250000000 : Int) * 305767305119899135741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082F01AtanMagnitude) = q11EdgeS002G016082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082F01AtanIndex_exact : atIdx q11EdgeS002G016082F01AtanReduced = q11EdgeS002G016082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G016082F01AtanReduced = N3.frac (13265902731250000000) (305767305119899135741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305767305119899135741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305767305119899135740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 305767305119899135741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199640083269899135740 rfl
  have hBridge13 : q11EdgeS002G016082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082F01AtanIndex]
theorem q11EdgeS002G016082F01AtanRatio_exact : (q11EdgeS002G016082F01AtanReduced - (q11EdgeS002G016082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082F01AtanReduced * ((q11EdgeS002G016082F01AtanIndex : Rat) / 4)) = q11EdgeS002G016082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G016082F01AtanReduced = N3.frac (13265902731250000000) (305767305119899135741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 305767305119899135741) * (305767305119899135741 : Int) = (13265902731250000000 : Int) * 305767305119899135741 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082F01AtanReduced - ((q11EdgeS002G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (305767305119899135741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305767305119899135741 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082F01AtanReduced * ((q11EdgeS002G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082F01AtanReduced * ((q11EdgeS002G016082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (305767305119899135741 : Int) = (13265902731250000000 : Int) * 305767305119899135741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F01AtanReduced - ((q11EdgeS002G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F01AtanReduced * ((q11EdgeS002G016082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (305767305119899135741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082F01AtanRatio = N3.frac (13265902731250000000) (305767305119899135741) := rfl
  have hInt35 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305767305119899135741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 305767305119899135741 = (13265902731250000000 : Int) * 305767305119899135741 := rfl
  have hBridge38 : ((q11EdgeS002G016082F01AtanReduced - ((q11EdgeS002G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F01AtanReduced * ((q11EdgeS002G016082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082F01AtanDown_exact : rdn q11EdgeS002G016082F01AtanRatio = q11EdgeS002G016082F01AtanDown := by
  have hBridge1 : q11EdgeS002G016082F01AtanRatio = N3.frac (13265902731250000000) (305767305119899135741) := rfl
  have hInt2 : 0 < (305767305119899135741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47702988716 : Int) * 305767305119899135741 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98494263888924701444 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((47702988716 : Int)+1) * 305767305119899135741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207273041230974434296 rfl
  have hBridge5 : (rdn q11EdgeS002G016082F01AtanRatio) = N3.frac (47702988716) 1099511627776 := root129_rdn_cert (47702988716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47702988716 : Int) * 274877906944 = (11925747179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082F01AtanRatio) = q11EdgeS002G016082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082F01AtanUp_exact : rup q11EdgeS002G016082F01AtanRatio = q11EdgeS002G016082F01AtanUp := by
  have hBridge1 : q11EdgeS002G016082F01AtanRatio = N3.frac (13265902731250000000) (305767305119899135741) := rfl
  have hInt2 : 0 < (305767305119899135741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47702988717 : Int)-1) * 305767305119899135741 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98494263888924701443 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (47702988717 : Int) * 305767305119899135741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207273041230974434297 rfl
  have hBridge5 : (rup q11EdgeS002G016082F01AtanRatio) = N3.frac (47702988717) 1099511627776 := root129_rup_cert (47702988717 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F01AtanUp = N3.frac (47702988717) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47702988717 : Int) * 1099511627776 = (47702988717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082F01AtanRatio) = q11EdgeS002G016082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082F01AtanH0 : Rat := ((8527649085620690108183580906251504356748996781101109443214127461983613196671364354656043274306564521775842193315254333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G016082F01AtanH1 : Rat := ((37601966797784516910146674962355249824015413051046961103760243437345386525639142183337185902427 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G016082F01AtanH2 : Rat := ((298530559744916939782420869507627595703707518396412933724723877264582733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G016082F01AtanH3 : Rat := ((564363910965027009588268130905621097554425408655 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G016082F01AtanH4 : Rat := ((829856489973060719488127 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G016082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F01AtanP1 : Rat := ((142223445777426458041 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G016082F01AtanP2 : Rat := ((20227508528804563797869840152174733557681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G016082F01AtanP3 : Rat := ((2876825962458867105597983185335579738774545584125842599762921 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G016082F01AtanP4 : Rat := ((409152101282861368950111842729065222569230559574733651382290015431203859354097761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G016082F01AtanP5 : Rat := ((58191021691523132249868345728739802307152536366866602697899919813833583706755308122472393353478546201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G016082F01AtanP6 : Rat := ((8276127618277387049194706145425577601200397348731708399144166346110280341437168788170972498456132174896818724525406452241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G016082F01AtanH6_exact : hsum (-q11EdgeS002G016082F01AtanDown ^ 2) 6 0 = q11EdgeS002G016082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge8 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (-142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082F01AtanH5_exact : hsum (-q11EdgeS002G016082F01AtanDown ^ 2) 5 1 = q11EdgeS002G016082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge8 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (-142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-142223445777426458041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH6)) = q11EdgeS002G016082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F01AtanDown ^ 2) 5 0 q11EdgeS002G016082F01AtanH6 q11EdgeS002G016082F01AtanH5 q11EdgeS002G016082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_544ee314bee00386 : q11EdgeS002G016082F01AtanH4 = N3.frac (829856489973060719488127) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanH4_exact : hsum (-q11EdgeS002G016082F01AtanDown ^ 2) 4 2 = q11EdgeS002G016082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge8 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (-142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F01AtanH4 = N3.frac (829856489973060719488127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_544ee314bee00386
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-142223445777426458041 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-142223445777426458041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH5) = N3.frac (-142223445777426458041) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-142223445777426458041 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829856489973060719488127 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH5)) = N3.frac (829856489973060719488127) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829856489973060719488127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829856489973060719488127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH5)) = q11EdgeS002G016082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F01AtanDown ^ 2) 4 1 q11EdgeS002G016082F01AtanH5 q11EdgeS002G016082F01AtanH4 q11EdgeS002G016082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7869e16844c32adc : q11EdgeS002G016082F01AtanH3 = N3.frac (564363910965027009588268130905621097554425408655) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanH3_exact : hsum (-q11EdgeS002G016082F01AtanDown ^ 2) 3 3 = q11EdgeS002G016082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge8 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (-142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F01AtanH3 = N3.frac (564363910965027009588268130905621097554425408655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7869e16844c32adc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F01AtanH4 = N3.frac (829856489973060719488127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_544ee314bee00386
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-142223445777426458041 : Int) * (829856489973060719488127 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-118025049504729044401873285196996636163179207 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH4) = N3.frac (-118025049504729044401873285196996636163179207) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-118025049504729044401873285196996636163179207 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564363910965027009588268130905621097554425408655 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH4)) = N3.frac (564363910965027009588268130905621097554425408655) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564363910965027009588268130905621097554425408655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564363910965027009588268130905621097554425408655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH4)) = q11EdgeS002G016082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F01AtanDown ^ 2) 3 2 q11EdgeS002G016082F01AtanH4 q11EdgeS002G016082F01AtanH3 q11EdgeS002G016082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_96cc6dade80076c8 : q11EdgeS002G016082F01AtanH2 = N3.frac (298530559744916939782420869507627595703707518396412933724723877264582733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanH2_exact : hsum (-q11EdgeS002G016082F01AtanDown ^ 2) 2 4 = q11EdgeS002G016082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge8 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (-142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F01AtanH2 = N3.frac (298530559744916939782420869507627595703707518396412933724723877264582733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_96cc6dade80076c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F01AtanH3 = N3.frac (564363910965027009588268130905621097554425408655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7869e16844c32adc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-142223445777426458041 : Int) * (564363910965027009588268130905621097554425408655 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-80265780089870852169398755449213841116227792143386789150590635744855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH3) = N3.frac (-80265780089870852169398755449213841116227792143386789150590635744855) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-80265780089870852169398755449213841116227792143386789150590635744855 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298530559744916939782420869507627595703707518396412933724723877264582733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH3)) = N3.frac (298530559744916939782420869507627595703707518396412933724723877264582733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298530559744916939782420869507627595703707518396412933724723877264582733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298530559744916939782420869507627595703707518396412933724723877264582733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH3)) = q11EdgeS002G016082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F01AtanDown ^ 2) 2 3 q11EdgeS002G016082F01AtanH3 q11EdgeS002G016082F01AtanH2 q11EdgeS002G016082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_19b324bf67da33c9 : q11EdgeS002G016082F01AtanH1 = N3.frac (37601966797784516910146674962355249824015413051046961103760243437345386525639142183337185902427) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanH1_exact : hsum (-q11EdgeS002G016082F01AtanDown ^ 2) 1 5 = q11EdgeS002G016082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge8 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (-142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F01AtanH1 = N3.frac (37601966797784516910146674962355249824015413051046961103760243437345386525639142183337185902427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_19b324bf67da33c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F01AtanH2 = N3.frac (298530559744916939782420869507627595703707518396412933724723877264582733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_96cc6dade80076c8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-142223445777426458041 : Int) * (298530559744916939782420869507627595703707518396412933724723877264582733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-42458044876785964094201359450058592215722863899540807995632066723579893987320146931997606053 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH2) = N3.frac (-42458044876785964094201359450058592215722863899540807995632066723579893987320146931997606053) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-42458044876785964094201359450058592215722863899540807995632066723579893987320146931997606053 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37601966797784516910146674962355249824015413051046961103760243437345386525639142183337185902427 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH2)) = N3.frac (37601966797784516910146674962355249824015413051046961103760243437345386525639142183337185902427) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37601966797784516910146674962355249824015413051046961103760243437345386525639142183337185902427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37601966797784516910146674962355249824015413051046961103760243437345386525639142183337185902427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH2)) = q11EdgeS002G016082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F01AtanDown ^ 2) 1 4 q11EdgeS002G016082F01AtanH2 q11EdgeS002G016082F01AtanH1 q11EdgeS002G016082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc4e1cf969c6fdf8 : q11EdgeS002G016082F01AtanH0 = N3.frac (8527649085620690108183580906251504356748996781101109443214127461983613196671364354656043274306564521775842193315254333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanH0_exact : hsum (-q11EdgeS002G016082F01AtanDown ^ 2) 0 6 = q11EdgeS002G016082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge8 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (-142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F01AtanH0 = N3.frac (8527649085620690108183580906251504356748996781101109443214127461983613196671364354656043274306564521775842193315254333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dc4e1cf969c6fdf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F01AtanH1 = N3.frac (37601966797784516910146674962355249824015413051046961103760243437345386525639142183337185902427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_19b324bf67da33c9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-142223445777426458041 : Int) * (37601966797784516910146674962355249824015413051046961103760243437345386525639142183337185902427 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5347881285989296225598715435847007913584254659063850813424828373350924468500318378358761516950021686343180835565507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH1) = N3.frac (-5347881285989296225598715435847007913584254659063850813424828373350924468500318378358761516950021686343180835565507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5347881285989296225598715435847007913584254659063850813424828373350924468500318378358761516950021686343180835565507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527649085620690108183580906251504356748996781101109443214127461983613196671364354656043274306564521775842193315254333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH1)) = N3.frac (8527649085620690108183580906251504356748996781101109443214127461983613196671364354656043274306564521775842193315254333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527649085620690108183580906251504356748996781101109443214127461983613196671364354656043274306564521775842193315254333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527649085620690108183580906251504356748996781101109443214127461983613196671364354656043274306564521775842193315254333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F01AtanDown ^ 2)) * q11EdgeS002G016082F01AtanH1)) = q11EdgeS002G016082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F01AtanDown ^ 2) 0 5 q11EdgeS002G016082F01AtanH1 q11EdgeS002G016082F01AtanH0 q11EdgeS002G016082F01AtanH1_exact hBridge33
theorem q11EdgeS002G016082F01AtanP0_exact : (q11EdgeS002G016082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fda0927733c60786 : q11EdgeS002G016082F01AtanP1 = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanP1_exact : (q11EdgeS002G016082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G016082F01AtanP1 = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fda0927733c60786
  have hBridge2 : q11EdgeS002G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge10 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (142223445777426458041 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F01AtanP0 * (q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142223445777426458041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (142223445777426458041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F01AtanP0 * (q11EdgeS002G016082F01AtanDown ^ 2)) = q11EdgeS002G016082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01AtanDown ^ 2) 0 q11EdgeS002G016082F01AtanP0 q11EdgeS002G016082F01AtanP1 q11EdgeS002G016082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cd07bac550dc4f86 : q11EdgeS002G016082F01AtanP2 = N3.frac (20227508528804563797869840152174733557681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanP2_exact : (q11EdgeS002G016082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G016082F01AtanP2 = N3.frac (20227508528804563797869840152174733557681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd07bac550dc4f86
  have hBridge2 : q11EdgeS002G016082F01AtanP1 = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fda0927733c60786
  have hBridge3 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge10 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142223445777426458041 : Int) * (142223445777426458041 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (20227508528804563797869840152174733557681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F01AtanP1 * (q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (20227508528804563797869840152174733557681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20227508528804563797869840152174733557681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (20227508528804563797869840152174733557681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F01AtanP1 * (q11EdgeS002G016082F01AtanDown ^ 2)) = q11EdgeS002G016082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01AtanDown ^ 2) 1 q11EdgeS002G016082F01AtanP1 q11EdgeS002G016082F01AtanP2 q11EdgeS002G016082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dda7ea40bb69ceda : q11EdgeS002G016082F01AtanP3 = N3.frac (2876825962458867105597983185335579738774545584125842599762921) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanP3_exact : (q11EdgeS002G016082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G016082F01AtanP3 = N3.frac (2876825962458867105597983185335579738774545584125842599762921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dda7ea40bb69ceda
  have hBridge2 : q11EdgeS002G016082F01AtanP2 = N3.frac (20227508528804563797869840152174733557681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd07bac550dc4f86
  have hBridge3 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge10 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20227508528804563797869840152174733557681 : Int) * (142223445777426458041 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2876825962458867105597983185335579738774545584125842599762921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F01AtanP2 * (q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (2876825962458867105597983185335579738774545584125842599762921) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2876825962458867105597983185335579738774545584125842599762921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2876825962458867105597983185335579738774545584125842599762921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F01AtanP2 * (q11EdgeS002G016082F01AtanDown ^ 2)) = q11EdgeS002G016082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01AtanDown ^ 2) 2 q11EdgeS002G016082F01AtanP2 q11EdgeS002G016082F01AtanP3 q11EdgeS002G016082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7f2f8c3c7a3f992 : q11EdgeS002G016082F01AtanP4 = N3.frac (409152101282861368950111842729065222569230559574733651382290015431203859354097761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanP4_exact : (q11EdgeS002G016082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G016082F01AtanP4 = N3.frac (409152101282861368950111842729065222569230559574733651382290015431203859354097761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7f2f8c3c7a3f992
  have hBridge2 : q11EdgeS002G016082F01AtanP3 = N3.frac (2876825962458867105597983185335579738774545584125842599762921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dda7ea40bb69ceda
  have hBridge3 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge10 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2876825962458867105597983185335579738774545584125842599762921 : Int) * (142223445777426458041 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (409152101282861368950111842729065222569230559574733651382290015431203859354097761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F01AtanP3 * (q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (409152101282861368950111842729065222569230559574733651382290015431203859354097761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409152101282861368950111842729065222569230559574733651382290015431203859354097761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (409152101282861368950111842729065222569230559574733651382290015431203859354097761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F01AtanP3 * (q11EdgeS002G016082F01AtanDown ^ 2)) = q11EdgeS002G016082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01AtanDown ^ 2) 3 q11EdgeS002G016082F01AtanP3 q11EdgeS002G016082F01AtanP4 q11EdgeS002G016082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5441e50fefebed32 : q11EdgeS002G016082F01AtanP5 = N3.frac (58191021691523132249868345728739802307152536366866602697899919813833583706755308122472393353478546201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanP5_exact : (q11EdgeS002G016082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G016082F01AtanP5 = N3.frac (58191021691523132249868345728739802307152536366866602697899919813833583706755308122472393353478546201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5441e50fefebed32
  have hBridge2 : q11EdgeS002G016082F01AtanP4 = N3.frac (409152101282861368950111842729065222569230559574733651382290015431203859354097761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7f2f8c3c7a3f992
  have hBridge3 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge10 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (409152101282861368950111842729065222569230559574733651382290015431203859354097761 : Int) * (142223445777426458041 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (58191021691523132249868345728739802307152536366866602697899919813833583706755308122472393353478546201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F01AtanP4 * (q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (58191021691523132249868345728739802307152536366866602697899919813833583706755308122472393353478546201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58191021691523132249868345728739802307152536366866602697899919813833583706755308122472393353478546201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (58191021691523132249868345728739802307152536366866602697899919813833583706755308122472393353478546201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F01AtanP4 * (q11EdgeS002G016082F01AtanDown ^ 2)) = q11EdgeS002G016082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01AtanDown ^ 2) 4 q11EdgeS002G016082F01AtanP4 q11EdgeS002G016082F01AtanP5 q11EdgeS002G016082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_48ea3a3d99a47651 : q11EdgeS002G016082F01AtanP6 = N3.frac (8276127618277387049194706145425577601200397348731708399144166346110280341437168788170972498456132174896818724525406452241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanP6_exact : (q11EdgeS002G016082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G016082F01AtanP6 = N3.frac (8276127618277387049194706145425577601200397348731708399144166346110280341437168788170972498456132174896818724525406452241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_48ea3a3d99a47651
  have hBridge2 : q11EdgeS002G016082F01AtanP5 = N3.frac (58191021691523132249868345728739802307152536366866602697899919813833583706755308122472393353478546201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5441e50fefebed32
  have hBridge3 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11925747179 : Int) * (11925747179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (142223445777426458041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F01AtanDown ^ 2) = (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanDown) := pow_two q11EdgeS002G016082F01AtanDown
  have hBridge10 : (q11EdgeS002G016082F01AtanDown ^ 2) = N3.frac (142223445777426458041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58191021691523132249868345728739802307152536366866602697899919813833583706755308122472393353478546201 : Int) * (142223445777426458041 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8276127618277387049194706145425577601200397348731708399144166346110280341437168788170972498456132174896818724525406452241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F01AtanP5 * (q11EdgeS002G016082F01AtanDown ^ 2)) = N3.frac (8276127618277387049194706145425577601200397348731708399144166346110280341437168788170972498456132174896818724525406452241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8276127618277387049194706145425577601200397348731708399144166346110280341437168788170972498456132174896818724525406452241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8276127618277387049194706145425577601200397348731708399144166346110280341437168788170972498456132174896818724525406452241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F01AtanP5 * (q11EdgeS002G016082F01AtanDown ^ 2)) = q11EdgeS002G016082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F01AtanDown ^ 2) 5 q11EdgeS002G016082F01AtanP5 q11EdgeS002G016082F01AtanP6 q11EdgeS002G016082F01AtanP5_exact hBridge19
def q11EdgeS002G016082F01AtanSeries : QI := ⟨((99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Rat) / (45045 * 2 ^ 494)), ((99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G016082F01AtanShifted : QI := ⟨((99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Rat) / (45045 * 2 ^ 494)), ((99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G016082F01AtanPositive : QI := ⟨((67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313 : Rat) / (859165191650390625 * 2 ^ 494)), ((67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G016082F01AtanValue : QI := ⟨((839717867167 : Rat) / 549755813888), ((26241183349 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_28222b3878223a06 : q11EdgeS002G016082F01AtanSeries.lo = N3.frac (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4af3b3aa1c70dd00 : q11EdgeS002G016082F01AtanSeries.hi = N3.frac (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanSeries_exact : atser q11EdgeS002G016082F01AtanRatio = q11EdgeS002G016082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082F01AtanRatio q11EdgeS002G016082F01AtanDown q11EdgeS002G016082F01AtanUp q11EdgeS002G016082F01AtanH0 q11EdgeS002G016082F01AtanP6 q11EdgeS002G016082F01AtanSeries
    q11EdgeS002G016082F01AtanDown_exact q11EdgeS002G016082F01AtanUp_exact q11EdgeS002G016082F01AtanH0_exact q11EdgeS002G016082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F01AtanDown = N3.frac (11925747179) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G016082F01AtanUp = N3.frac (47702988717) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082F01AtanH0 = N3.frac (8527649085620690108183580906251504356748996781101109443214127461983613196671364354656043274306564521775842193315254333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dc4e1cf969c6fdf8
  have hBridge7 : q11EdgeS002G016082F01AtanP6 = N3.frac (8276127618277387049194706145425577601200397348731708399144166346110280341437168788170972498456132174896818724525406452241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_48ea3a3d99a47651
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11925747179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11925747179 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11925747179 : Int) * (8527649085620690108183580906251504356748996781101109443214127461983613196671364354656043274306564521775842193315254333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (101698587026342874521703544806847141547005557973296636456181141272697504824430695642620463593863435026749734107278567019442276607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanH0) = N3.frac (101698587026342874521703544806847141547005557973296636456181141272697504824430695642620463593863435026749734107278567019442276607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11925747179 : Int) * (8276127618277387049194706145425577601200397348731708399144166346110280341437168788170972498456132174896818724525406452241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (98699005596715537441424901035543045831961225695316250668944147816431413404793472481276823843149800140026870520083244111641503978139 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanP6) = N3.frac (98699005596715537441424901035543045831961225695316250668944147816431413404793472481276823843149800140026870520083244111641503978139) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (98699005596715537441424901035543045831961225695316250668944147816431413404793472481276823843149800140026870520083244111641503978139 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (98699005596715537441424901035543045831961225695316250668944147816431413404793472481276823843149800140026870520083244111641503978139 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanP6) / (13 : Rat)) = N3.frac (98699005596715537441424901035543045831961225695316250668944147816431413404793472481276823843149800140026870520083244111641503978139) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((101698587026342874521703544806847141547005557973296636456181141272697504824430695642620463593863435026749734107278567019442276607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (98699005596715537441424901035543045831961225695316250668944147816431413404793472481276823843149800140026870520083244111641503978139 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanH0) - ((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanP6) / (13 : Rat))) = N3.frac (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((101698587026342874521703544806847141547005557973296636456181141272697504824430695642620463593863435026749734107278567019442276607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (98699005596715537441424901035543045831961225695316250668944147816431413404793472481276823843149800140026870520083244111641503978139 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99893663735507893216601453589515988091878075410411563279357688528830064347913311940171816496508537704773054571124256758910288458245389630969112700621811 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanH0) + ((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanP6) / (13 : Rat))) = N3.frac (99893663735507893216601453589515988091878075410411563279357688528830064347913311940171816496508537704773054571124256758910288458245389630969112700621811) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47702988717 : Int) * 274877906944 - (11925747179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G016082F01AtanUp - q11EdgeS002G016082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((99893663735507893216601453589515988091878075410411563279357688528830064347913311940171816496508537704773054571124256758910288458245389630969112700621811 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanH0) + ((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F01AtanUp - q11EdgeS002G016082F01AtanDown)) = N3.frac (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082F01AtanSeries.lo = N3.frac (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28222b3878223a06
  have hBridge52 : q11EdgeS002G016082F01AtanSeries.hi = N3.frac (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af3b3aa1c70dd00
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanH0) - ((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanP6) / (13 : Rat))) = q11EdgeS002G016082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanH0) + ((q11EdgeS002G016082F01AtanDown * q11EdgeS002G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F01AtanUp - q11EdgeS002G016082F01AtanDown)) = q11EdgeS002G016082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_61605097d3bb3bbe : q11EdgeS002G016082F01AtanShifted.lo = N3.frac (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a78ea8e97d6a55d : q11EdgeS002G016082F01AtanShifted.hi = N3.frac (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanShifted_exact : atanS q11EdgeS002G016082F01AtanReduced = q11EdgeS002G016082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082F01AtanReduced q11EdgeS002G016082F01AtanRatio q11EdgeS002G016082F01AtanIndex q11EdgeS002G016082F01AtanSeries q11EdgeS002G016082F01AtanShifted
    q11EdgeS002G016082F01AtanIndex_exact q11EdgeS002G016082F01AtanRatio_exact q11EdgeS002G016082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F01AtanSeries.lo = N3.frac (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28222b3878223a06
  have hBridge5 : q11EdgeS002G016082F01AtanSeries.hi = N3.frac (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af3b3aa1c70dd00
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082F01AtanSeries.lo) = N3.frac (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082F01AtanSeries.hi) = N3.frac (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082F01AtanShifted.lo = N3.frac (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61605097d3bb3bbe
  have hBridge17 : q11EdgeS002G016082F01AtanShifted.hi = N3.frac (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a78ea8e97d6a55d
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082F01AtanSeries.lo) = q11EdgeS002G016082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082F01AtanSeries.hi) = q11EdgeS002G016082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2cef935949509a86 : q11EdgeS002G016082F01AtanPositive.lo = N3.frac (67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_139cb637ee4ac39c : q11EdgeS002G016082F01AtanPositive.hi = N3.frac (67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F01AtanPositive_exact : atanP q11EdgeS002G016082F01AtanMagnitude = q11EdgeS002G016082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082F01AtanMagnitude q11EdgeS002G016082F01AtanReduced q11EdgeS002G016082F01AtanShifted q11EdgeS002G016082F01AtanPositive
    q11EdgeS002G016082F01AtanReduced_exact q11EdgeS002G016082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F01AtanMagnitude = N3.frac (305767305119899135741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (305767305119899135741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292501402388649135740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082F01AtanShifted.lo = N3.frac (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61605097d3bb3bbe
  have hBridge24 : q11EdgeS002G016082F01AtanShifted.hi = N3.frac (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a78ea8e97d6a55d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (99893663737603282038098772782142822711162245922408988885255944018454366813327193331088169101707147361054749279008067817198561097286417863312213320111091 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F01AtanShifted.hi) = N3.frac (67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (99893663735507892532617344804277313622803511234098255663866394460288447212130367572302121601289773409524665338096141788524075754068507937293490132118541 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F01AtanShifted.lo) = N3.frac (67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082F01AtanPositive.lo = N3.frac (67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cef935949509a86
  have hBridge46 : q11EdgeS002G016082F01AtanPositive.hi = N3.frac (67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_139cb637ee4ac39c
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F01AtanShifted.hi) = q11EdgeS002G016082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F01AtanShifted.lo) = q11EdgeS002G016082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082F01AtanValue_exact : atanI q11EdgeS002G016082F01AtanArgument = q11EdgeS002G016082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082F01AtanArgument q11EdgeS002G016082F01AtanMagnitude q11EdgeS002G016082F01AtanPositive q11EdgeS002G016082F01AtanValue
    q11EdgeS002G016082F01AtanMagnitude_exact q11EdgeS002G016082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F01AtanArgument = N3.frac (305767305119899135741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (305767305119899135741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305767305119899135741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F01AtanPositive.lo = N3.frac (67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cef935949509a86
  have hBridge10 : q11EdgeS002G016082F01AtanPositive.hi = N3.frac (67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_139cb637ee4ac39c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679435734334 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5122494846207588834297038935873850078563053138826562093785442675599295557780451373958322965995291017879571946649931035140449131424272049409339370651384978296052645888 rfl
  have hInt13 : (67120950015007960572627593523441804622346146226014223781294060602648583670197151944904451565292363191771288009322290004432673527112898293381648083716344719360723852313 : Int) * 1099511627776 < ((1679435734334 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38820993731599870560260475819136517497201197903780820871980408963877226309449655613016423412909395182399929338463744379961255263723709454222485934948615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G016082F01AtanPositive.lo) = N3.frac (1679435734334) 1099511627776 := root129_rdn_cert (1679435734334 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679435734336 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5122509431975889187811319877685236611074045588177758833521081150837159120425859556801712187098961890484611570522792505844112772259401717732689538346226466087675887615 rfl
  have hInt17 : (67120950015047926955932207587612761572035737058462194572522749670174050386989726811599187680724731339001886303688430676886755156448354173623712452631029443468238447591 : Int) * 1099511627776 ≤ (1679435734336 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38820979145831570206746194877325130964690205454429624132244770488639362746804247430173034191805724309794889714590882909257591622888579785899135767253773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G016082F01AtanPositive.hi) = N3.frac (1679435734336) 1099511627776 := root129_rup_cert (1679435734336 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082F01AtanValue.lo = N3.frac (839717867167) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G016082F01AtanValue.hi = N3.frac (26241183349) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679435734334 : Int) * 549755813888 = (839717867167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082F01AtanPositive.lo) = q11EdgeS002G016082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679435734336 : Int) * 17179869184 = (26241183349 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082F01AtanPositive.hi) = q11EdgeS002G016082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082F01 : EV := ⟨⟨((114012891473 : Rat) / 68719476736), ((912103131787 : Rat) / 549755813888)⟩, ⟨((747652166823 : Rat) / 549755813888), ((1495304333647 : Rat) / 1099511627776)⟩, ⟨((839717867167 : Rat) / 549755813888), ((26241183349 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS002G016082F01AtU_exact : edge q11EdgeS002G016082F01U q11EdgeS002G016082Y = q11EdgeS002G016082F01 := by
  refine q11Edge082_exact q11EdgeS002G016082F01U q11EdgeS002G016082Y q11EdgeS002G016082F01LogArgument q11EdgeS002G016082F01AtanArgument q11EdgeS002G016082F01LogValue q11EdgeS002G016082F01AtanValue q11EdgeS002G016082F01
    q11EdgeS002G016082F01LogArgument_exact q11EdgeS002G016082F01AtanArgument_exact q11EdgeS002G016082F01LogValue_exact q11EdgeS002G016082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F01U = N3.frac (305767305119899135741) (78554548910875045000) := rfl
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
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (305767305119899135741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305767305119899135741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082F01LogValue.lo = N3.frac (747652166823) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G016082F01LogValue.hi = N3.frac (1495304333647) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747652166823 : Int) * (549755813888 : Int) = (747652166823 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.lo) = N3.frac (747652166823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1495304333647 : Int) * (1099511627776 : Int) = (1495304333647 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.hi) = N3.frac (1495304333647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082F01AtanValue.lo = N3.frac (839717867167) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G016082F01AtanValue.hi = N3.frac (26241183349) (17179869184) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747652166823 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197896352935 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.lo) - (1 : Rat)) = N3.frac (197896352935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8637163994220562867648724992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305767305119899135741 : Int) * (197896352935 : Int) * (8637163994220562867648724992000 : Int) = (12102046905998278371640481749967 : Int) * 78554548910875045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.lo) - (1 : Rat))) = N3.frac (12102046905998278371640481749967) (8637163994220562867648724992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (839717867167 : Int) * (539822749638785179228045312 : Int) = (139245194344126624998359375 : Int) * 15710909782175009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082F01AtanValue.lo) = N3.frac (139245194344126624998359375) (539822749638785179228045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8637163994220562867648724992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8637163994220562867648724992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12102046905998278371640481749967 : Int) * 539822749638785179228045312 + (139245194344126624998359375 : Int) * 8637163994220562867648724992000) * (8637163994220562867648724992000 : Int) = (14329970015504304371614231749967 : Int) * 8637163994220562867648724992000 * 539822749638785179228045312 := rfl
  have hBridge57 : ((q11EdgeS002G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F01AtanValue.lo)) = N3.frac (14329970015504304371614231749967) (8637163994220562867648724992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1495304333647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395792705871 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.hi) - (1 : Rat)) = N3.frac (395792705871) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305767305119899135741 : Int) * (395792705871 : Int) * (86371639942205628676487249920000 : Int) = (121020469060288551021524716635411 : Int) * 78554548910875045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.hi) - (1 : Rat))) = N3.frac (121020469060288551021524716635411) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16869460926212036850876416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (26241183349 : Int) * (16869460926212036850876416 : Int) = (4351412323259139024453125 : Int) * 15710909782175009 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082F01AtanValue.hi) = N3.frac (4351412323259139024453125) (16869460926212036850876416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16869460926212036850876416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((121020469060288551021524716635411 : Int) * 16869460926212036850876416 + (4351412323259139024453125 : Int) * 86371639942205628676487249920000) * (86371639942205628676487249920000 : Int) = (143299700155375342826724716635411 : Int) * 86371639942205628676487249920000 * 16869460926212036850876416 := rfl
  have hBridge77 : ((q11EdgeS002G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F01AtanValue.hi)) = N3.frac (143299700155375342826724716635411) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8637163994220562867648724992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1824206263568 : Int) * 8637163994220562867648724992000 ≤ (14329970015504304371614231749967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7253921900792836938416512827392 rfl
  have hInt80 : (14329970015504304371614231749967 : Int) * 1099511627776 < ((1824206263568 : Int)+1) * 8637163994220562867648724992000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1383242093427725929232212164607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F01AtanValue.lo))) = N3.frac (1824206263568) 1099511627776 := root129_rdn_cert (1824206263568 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86371639942205628676487249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1824206263574 : Int)-1) * 86371639942205628676487249920000 < (143299700155375342826724716635411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6047755281870927115651368615935 rfl
  have hInt84 : (143299700155375342826724716635411 : Int) * 1099511627776 ≤ (1824206263574 : Int) * 86371639942205628676487249920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80323884660334701560835881304064 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F01AtanValue.hi))) = N3.frac (1824206263574) 1099511627776 := root129_rup_cert (1824206263574 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082F01.g.lo = N3.frac (114012891473) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1824206263568 : Int) * 68719476736 = (114012891473 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F01AtanValue.lo))) = q11EdgeS002G016082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082F01.g.hi = N3.frac (912103131787) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1824206263574 : Int) * 549755813888 = (912103131787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F01AtanValue.hi))) = q11EdgeS002G016082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082F01.l.lo = N3.frac (747652166823) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747652166823 : Int) * 549755813888 = (747652166823 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.lo) = q11EdgeS002G016082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082F01.l.hi = N3.frac (1495304333647) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1495304333647 : Int) * 1099511627776 = (1495304333647 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F01LogValue.hi) = q11EdgeS002G016082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082F01.a.lo = N3.frac (839717867167) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839717867167 : Int) * 549755813888 = (839717867167 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G016082F01AtanValue.lo = q11EdgeS002G016082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082F01.a.hi = N3.frac (26241183349) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26241183349 : Int) * 17179869184 = (26241183349 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS002G016082F01AtanValue.hi = q11EdgeS002G016082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082F01_exact : edge (q11EdgeS002G016082X + frequencyEdge 1) q11EdgeS002G016082Y = q11EdgeS002G016082F01 := by
  rw [q11EdgeS002G016082F01U_exact]
  exact q11EdgeS002G016082F01AtU_exact

end Li2Lean.P0.Q11Data
end
