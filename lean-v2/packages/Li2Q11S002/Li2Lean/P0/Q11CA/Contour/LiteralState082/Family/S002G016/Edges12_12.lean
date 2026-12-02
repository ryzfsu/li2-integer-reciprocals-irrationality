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
def q11EdgeS002G016082F03U : Rat := ((462876402941649225741 : Rat) / 78554548910875045000)
def q11EdgeS002G016082F03LogArgument : Rat := ((214430548575475002210589554602624776999081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082F03AtanArgument : Rat := ((462876402941649225741 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082F03U_exact : q11EdgeS002G016082X + frequencyEdge 3 = q11EdgeS002G016082F03U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 2 + (7 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (462876402941649225741 : Int) * 78554548910875045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G016082X + frequencyEdge 3) = N3.frac (462876402941649225741) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082F03U = N3.frac (462876402941649225741) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (462876402941649225741 : Int) * 78554548910875045000 = (462876402941649225741 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X + frequencyEdge 3) = q11EdgeS002G016082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082F03LogArgument_exact : q11EdgeS002G016082F03U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082F03LogArgument := by
  have hBridge1 : q11EdgeS002G016082F03U = N3.frac (462876402941649225741) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462876402941649225741 : Int) * (462876402941649225741 : Int) * (6170817154591059718602667603752025000000 : Int) = (214254564400200016000862992102624776999081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082F03U * q11EdgeS002G016082F03U) = N3.frac (214254564400200016000862992102624776999081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03U ^ 2) = (q11EdgeS002G016082F03U * q11EdgeS002G016082F03U) := pow_two q11EdgeS002G016082F03U
  have hBridge8 : (q11EdgeS002G016082F03U ^ 2) = N3.frac (214254564400200016000862992102624776999081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((214254564400200016000862992102624776999081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (214430548575475002210589554602624776999081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082F03U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (214430548575475002210589554602624776999081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082F03LogArgument = N3.frac (214430548575475002210589554602624776999081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214430548575475002210589554602624776999081 : Int) * 6170817154591059718602667603752025000000 = (214430548575475002210589554602624776999081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082F03U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082F03AtanArgument_exact : q11EdgeS002G016082F03U / q11EdgeS002G016082Y = q11EdgeS002G016082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G016082F03U = N3.frac (462876402941649225741) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (462876402941649225741 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (462876402941649225741 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082F03U / q11EdgeS002G016082Y) = N3.frac (462876402941649225741) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082F03AtanArgument = N3.frac (462876402941649225741) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (462876402941649225741 : Int) * 13265902731250000000 = (462876402941649225741 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082F03U / q11EdgeS002G016082Y) = q11EdgeS002G016082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082F03LogK : Int := 5
def q11EdgeS002G016082F03LogDown : Rat := ((298492783151 : Rat) / 274877906944)
def q11EdgeS002G016082F03LogUp : Rat := ((1193971132605 : Rat) / 1099511627776)
def q11EdgeS002G016082F03LogY : Rat := ((23614876207 : Rat) / 573370690095)
theorem q11EdgeS002G016082F03LogK_exact : logRed q11EdgeS002G016082F03LogArgument = q11EdgeS002G016082F03LogK := by
  have hBridge1 : q11EdgeS002G016082F03LogArgument = N3.frac (214430548575475002210589554602624776999081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-384937655434639590953539480935662304679 : Int) * 214430548575475002210589554602624776999081 + (13376249944595389846587600425532676651757 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082F03LogArgument.num = (214430548575475002210589554602624776999081 : Int) ∧ q11EdgeS002G016082F03LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (-384937655434639590953539480935662304679) (13376249944595389846587600425532676651757) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 214430548575475002210589554602624776999081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214430548575475002210589554602624776999081 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214430548575475002210589554602624776999081 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (214430548575475002210589554602624776999081 : Int) * 1 * (197466148946913910995285363320064800000000 : Int) = (214430548575475002210589554602624776999081 : Int) * 6170817154591059718602667603752025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082F03LogArgument / pow2z (5 : Int)) = N3.frac (214430548575475002210589554602624776999081) (197466148946913910995285363320064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (197466148946913910995285363320064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197466148946913910995285363320064799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214430548575475002210589554602624776999081 : Int) * 3 ≤ (4 : Int) * 197466148946913910995285363320064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146572950061230637349372789472384869002757 rfl
  have hBridge42 : (q11EdgeS002G016082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (197466148946913910995285363320064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197466148946913910995285363320064799999999 rfl
  have hInt45 : (2 : Int) * 197466148946913910995285363320064800000000 ≤ (214430548575475002210589554602624776999081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248359347832597184641197937167744730997243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G016082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G016082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214430548575475002210589554602624776999081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G016082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G016082F03LogDown_exact : rdn (q11EdgeS002G016082F03LogArgument / pow2z q11EdgeS002G016082F03LogK) = q11EdgeS002G016082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F03LogArgument = N3.frac (214430548575475002210589554602624776999081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197466148946913910995285363320064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214430548575475002210589554602624776999081 : Int) * 1 * (197466148946913910995285363320064800000000 : Int) = (214430548575475002210589554602624776999081 : Int) * 6170817154591059718602667603752025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F03LogArgument / pow2z q11EdgeS002G016082F03LogK) = N3.frac (214430548575475002210589554602624776999081) (197466148946913910995285363320064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197466148946913910995285363320064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193971132604 : Int) * 197466148946913910995285363320064800000000 ≤ (214430548575475002210589554602624776999081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24193491438405378313394385735815566073856 rfl
  have hInt18 : (214430548575475002210589554602624776999081 : Int) * 1099511627776 < ((1193971132604 : Int)+1) * 197466148946913910995285363320064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173272657508508532681890977584249233926143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082F03LogArgument / pow2z q11EdgeS002G016082F03LogK)) = N3.frac (1193971132604) 1099511627776 := root129_rdn_cert (1193971132604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F03LogDown = N3.frac (298492783151) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193971132604 : Int) * 274877906944 = (298492783151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082F03LogArgument / pow2z q11EdgeS002G016082F03LogK)) = q11EdgeS002G016082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F03LogUp_exact : rup (q11EdgeS002G016082F03LogArgument / pow2z q11EdgeS002G016082F03LogK) = q11EdgeS002G016082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F03LogArgument = N3.frac (214430548575475002210589554602624776999081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197466148946913910995285363320064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214430548575475002210589554602624776999081 : Int) * 1 * (197466148946913910995285363320064800000000 : Int) = (214430548575475002210589554602624776999081 : Int) * 6170817154591059718602667603752025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F03LogArgument / pow2z q11EdgeS002G016082F03LogK) = N3.frac (214430548575475002210589554602624776999081) (197466148946913910995285363320064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197466148946913910995285363320064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193971132605 : Int)-1) * 197466148946913910995285363320064800000000 < (214430548575475002210589554602624776999081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24193491438405378313394385735815566073855 rfl
  have hInt18 : (214430548575475002210589554602624776999081 : Int) * 1099511627776 ≤ (1193971132605 : Int) * 197466148946913910995285363320064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173272657508508532681890977584249233926144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082F03LogArgument / pow2z q11EdgeS002G016082F03LogK)) = N3.frac (1193971132605) 1099511627776 := root129_rup_cert (1193971132605 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F03LogUp = N3.frac (1193971132605) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193971132605 : Int) * 1099511627776 = (1193971132605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082F03LogArgument / pow2z q11EdgeS002G016082F03LogK)) = q11EdgeS002G016082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F03LogY_exact : logCoordinate q11EdgeS002G016082F03LogDown = q11EdgeS002G016082F03LogY := by
  have hBridge1 : q11EdgeS002G016082F03LogDown = N3.frac (298492783151) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((298492783151 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (23614876207 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082F03LogDown - (1 : Rat)) = N3.frac (23614876207) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((298492783151 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (573370690095 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082F03LogDown + (1 : Rat)) = N3.frac (573370690095) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23614876207 : Int) * 274877906944 * (573370690095 : Int) = (23614876207 : Int) * 274877906944 * (573370690095 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082F03LogDown - (1 : Rat)) / (q11EdgeS002G016082F03LogDown + (1 : Rat))) = N3.frac (23614876207) (573370690095) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082F03LogDown = ((q11EdgeS002G016082F03LogDown - (1 : Rat)) / (q11EdgeS002G016082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082F03LogDown = N3.frac (23614876207) (573370690095) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt23 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23614876207 : Int) * 573370690095 = (23614876207 : Int) * 573370690095 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082F03LogDown = q11EdgeS002G016082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082F03LogH0 : Rat := ((42266210891673242880966252921709516428116740045965487463324294986175219763355168764110295686658066953168421835097694724 : Rat) / 42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875)
def q11EdgeS002G016082F03LogH1 : Rat := ((42874361408807624694349583803585268703172740655615079581070416533796971378366557386842060459001 : Rat) / 128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875)
def q11EdgeS002G016082F03LogH2 : Rat := ((78264027949050420123574868993274398073856799221831103907574150273621024 : Rat) / 390845950883968821141929948406651116741092286055467297943784424948296875)
def q11EdgeS002G016082F03LogH3 : Rat := ((170063063157561340749590420549581088486792365201 : Rat) / 1188870743462045889985543878925076221560800956875)
def q11EdgeS002G016082F03LogH4 : Rat := ((402368043584958806062324 : Rat) / 3616293430860181842199275)
def q11EdgeS002G016082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F03LogP1 : Rat := ((557662378271934706849 : Rat) / 328753948260016531109025)
def q11EdgeS002G016082F03LogP2 : Rat := ((310987328139910394638240938633051567508801 : Rat) / 108079158496549626362322170811370565596436450625)
def q11EdgeS002G016082F03LogP3 : Rat := ((173425933022936995292360193198137557585794978381583733162478049 : Rat) / 35531450080360801921993631673331919703735662368678845267616765904390625)
def q11EdgeS002G016082F03LogP4 : Rat := ((96713118263600303595519070779237677721058907159602589654317234116026029941212457601 : Rat) / 11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625)
def q11EdgeS002G016082F03LogP5 : Rat := ((53933267540974229608063931620654875567464210731476897993891584216513801073505779413914741539354776809249 : Rat) / 3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625)
def q11EdgeS002G016082F03LogP6 : Rat := ((30076554244876228618114454307936273237959356247249479054900340441153137323076061584393636681722129693089093962352950406846401 : Rat) / 1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625)
theorem q11EdgeS002G016082F03LogH6_exact : hsum (q11EdgeS002G016082F03LogY ^ 2) 6 0 = q11EdgeS002G016082F03LogH6 := by
  have hBridge1 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt2 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge6 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge8 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082F03LogH5_exact : hsum (q11EdgeS002G016082F03LogY ^ 2) 5 1 = q11EdgeS002G016082F03LogH5 := by
  have hBridge1 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt2 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge6 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge8 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (557662378271934706849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 328753948260016531109025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH6)) = q11EdgeS002G016082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 5 0 q11EdgeS002G016082F03LogH6 q11EdgeS002G016082F03LogH5 q11EdgeS002G016082F03LogH6_exact hBridge32
theorem q11EdgeS002G016082F03LogH4_exact : hsum (q11EdgeS002G016082F03LogY ^ 2) 4 2 = q11EdgeS002G016082F03LogH4 := by
  have hBridge1 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt2 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge6 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge8 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F03LogH4 = N3.frac (402368043584958806062324) (3616293430860181842199275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3616293430860181842199275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (557662378271934706849 : Int) * (1 : Int) * (3616293430860181842199275 : Int) = (557662378271934706849 : Int) * 328753948260016531109025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH5) = N3.frac (557662378271934706849) (3616293430860181842199275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3616293430860181842199275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3616293430860181842199275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3616293430860181842199275 + (557662378271934706849 : Int) * 9) * (3616293430860181842199275 : Int) = (402368043584958806062324 : Int) * 9 * 3616293430860181842199275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH5)) = N3.frac (402368043584958806062324) (3616293430860181842199275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3616293430860181842199275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3616293430860181842199275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402368043584958806062324 : Int) * 3616293430860181842199275 = (402368043584958806062324 : Int) * 3616293430860181842199275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH5)) = q11EdgeS002G016082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 4 1 q11EdgeS002G016082F03LogH5 q11EdgeS002G016082F03LogH4 q11EdgeS002G016082F03LogH5_exact hBridge32
theorem q11EdgeS002G016082F03LogH3_exact : hsum (q11EdgeS002G016082F03LogY ^ 2) 3 3 = q11EdgeS002G016082F03LogH3 := by
  have hBridge1 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt2 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge6 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge8 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F03LogH3 = N3.frac (170063063157561340749590420549581088486792365201) (1188870743462045889985543878925076221560800956875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F03LogH4 = N3.frac (402368043584958806062324) (3616293430860181842199275) := rfl
  have hInt19 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3616293430860181842199275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1188870743462045889985543878925076221560800956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (557662378271934706849 : Int) * (402368043584958806062324 : Int) * (1188870743462045889985543878925076221560800956875 : Int) = (224385520126213608798437845998771120963657076 : Int) * 328753948260016531109025 * 3616293430860181842199275 := rfl
  have hBridge23 : ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH4) = N3.frac (224385520126213608798437845998771120963657076) (1188870743462045889985543878925076221560800956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1188870743462045889985543878925076221560800956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1188870743462045889985543878925076221560800956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1188870743462045889985543878925076221560800956875 + (224385520126213608798437845998771120963657076 : Int) * 7) * (1188870743462045889985543878925076221560800956875 : Int) = (170063063157561340749590420549581088486792365201 : Int) * 7 * 1188870743462045889985543878925076221560800956875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH4)) = N3.frac (170063063157561340749590420549581088486792365201) (1188870743462045889985543878925076221560800956875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1188870743462045889985543878925076221560800956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1188870743462045889985543878925076221560800956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170063063157561340749590420549581088486792365201 : Int) * 1188870743462045889985543878925076221560800956875 = (170063063157561340749590420549581088486792365201 : Int) * 1188870743462045889985543878925076221560800956875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH4)) = q11EdgeS002G016082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 3 2 q11EdgeS002G016082F03LogH4 q11EdgeS002G016082F03LogH3 q11EdgeS002G016082F03LogH4_exact hBridge32
theorem q11EdgeS002G016082F03LogH2_exact : hsum (q11EdgeS002G016082F03LogY ^ 2) 2 4 = q11EdgeS002G016082F03LogH2 := by
  have hBridge1 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt2 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge6 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge8 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F03LogH2 = N3.frac (78264027949050420123574868993274398073856799221831103907574150273621024) (390845950883968821141929948406651116741092286055467297943784424948296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F03LogH3 = N3.frac (170063063157561340749590420549581088486792365201) (1188870743462045889985543878925076221560800956875) := rfl
  have hInt19 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1188870743462045889985543878925076221560800956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390845950883968821141929948406651116741092286055467297943784424948296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (557662378271934706849 : Int) * (170063063157561340749590420549581088486792365201 : Int) * (390845950883968821141929948406651116741092286055467297943784424948296875 : Int) = (94837772256655895188879311944174725638342010737644318817265283961649 : Int) * 328753948260016531109025 * 1188870743462045889985543878925076221560800956875 := rfl
  have hBridge23 : ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH3) = N3.frac (94837772256655895188879311944174725638342010737644318817265283961649) (390845950883968821141929948406651116741092286055467297943784424948296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390845950883968821141929948406651116741092286055467297943784424948296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390845950883968821141929948406651116741092286055467297943784424948296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 390845950883968821141929948406651116741092286055467297943784424948296875 + (94837772256655895188879311944174725638342010737644318817265283961649 : Int) * 5) * (390845950883968821141929948406651116741092286055467297943784424948296875 : Int) = (78264027949050420123574868993274398073856799221831103907574150273621024 : Int) * 5 * 390845950883968821141929948406651116741092286055467297943784424948296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH3)) = N3.frac (78264027949050420123574868993274398073856799221831103907574150273621024) (390845950883968821141929948406651116741092286055467297943784424948296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390845950883968821141929948406651116741092286055467297943784424948296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390845950883968821141929948406651116741092286055467297943784424948296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78264027949050420123574868993274398073856799221831103907574150273621024 : Int) * 390845950883968821141929948406651116741092286055467297943784424948296875 = (78264027949050420123574868993274398073856799221831103907574150273621024 : Int) * 390845950883968821141929948406651116741092286055467297943784424948296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH3)) = q11EdgeS002G016082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 2 3 q11EdgeS002G016082F03LogH3 q11EdgeS002G016082F03LogH2 q11EdgeS002G016082F03LogH3_exact hBridge32
theorem q11EdgeS002G016082F03LogH1_exact : hsum (q11EdgeS002G016082F03LogY ^ 2) 1 5 = q11EdgeS002G016082F03LogH1 := by
  have hBridge1 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt2 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge6 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge8 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F03LogH1 = N3.frac (42874361408807624694349583803585268703172740655615079581070416533796971378366557386842060459001) (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F03LogH2 = N3.frac (78264027949050420123574868993274398073856799221831103907574150273621024) (390845950883968821141929948406651116741092286055467297943784424948296875) := rfl
  have hInt19 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (390845950883968821141929948406651116741092286055467297943784424948296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (557662378271934706849 : Int) * (78264027949050420123574868993274398073856799221831103907574150273621024 : Int) * (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 : Int) = (43644903959208625625158784008052489189975255478346061866656985415013085860022478299163193376 : Int) * 328753948260016531109025 * 390845950883968821141929948406651116741092286055467297943784424948296875 := rfl
  have hBridge23 : ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH2) = N3.frac (43644903959208625625158784008052489189975255478346061866656985415013085860022478299163193376) (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 + (43644903959208625625158784008052489189975255478346061866656985415013085860022478299163193376 : Int) * 3) * (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 : Int) = (42874361408807624694349583803585268703172740655615079581070416533796971378366557386842060459001 : Int) * 3 * 128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH2)) = N3.frac (42874361408807624694349583803585268703172740655615079581070416533796971378366557386842060459001) (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42874361408807624694349583803585268703172740655615079581070416533796971378366557386842060459001 : Int) * 128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 = (42874361408807624694349583803585268703172740655615079581070416533796971378366557386842060459001 : Int) * 128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH2)) = q11EdgeS002G016082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 1 4 q11EdgeS002G016082F03LogH2 q11EdgeS002G016082F03LogH1 q11EdgeS002G016082F03LogH2_exact hBridge32
theorem q11EdgeS002G016082F03LogH0_exact : hsum (q11EdgeS002G016082F03LogY ^ 2) 0 6 = q11EdgeS002G016082F03LogH0 := by
  have hBridge1 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt2 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge6 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge8 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F03LogH0 = N3.frac (42266210891673242880966252921709516428116740045965487463324294986175219763355168764110295686658066953168421835097694724) (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F03LogH1 = N3.frac (42874361408807624694349583803585268703172740655615079581070416533796971378366557386842060459001) (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875) := rfl
  have hInt19 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (557662378271934706849 : Int) * (42874361408807624694349583803585268703172740655615079581070416533796971378366557386842060459001 : Int) * (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 : Int) = (23909418350126117032624692135111613169133405138759757958231563001349925877802234260679962589442500365159571318397849 : Int) * 328753948260016531109025 * 128492149514545248206173275058731648641948296200410200557611278645145874877519604725628691796875 := rfl
  have hBridge23 : ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH1) = N3.frac (23909418350126117032624692135111613169133405138759757958231563001349925877802234260679962589442500365159571318397849) (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 + (23909418350126117032624692135111613169133405138759757958231563001349925877802234260679962589442500365159571318397849 : Int) * 1) * (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 : Int) = (42266210891673242880966252921709516428116740045965487463324294986175219763355168764110295686658066953168421835097694724 : Int) * 1 * 42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH1)) = N3.frac (42266210891673242880966252921709516428116740045965487463324294986175219763355168764110295686658066953168421835097694724) (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42266210891673242880966252921709516428116740045965487463324294986175219763355168764110295686658066953168421835097694724 : Int) * 42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 = (42266210891673242880966252921709516428116740045965487463324294986175219763355168764110295686658066953168421835097694724 : Int) * 42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F03LogY ^ 2) * q11EdgeS002G016082F03LogH1)) = q11EdgeS002G016082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 0 5 q11EdgeS002G016082F03LogH1 q11EdgeS002G016082F03LogH0 q11EdgeS002G016082F03LogH1_exact hBridge32
theorem q11EdgeS002G016082F03LogP0_exact : (q11EdgeS002G016082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F03LogP0 := by
  have hBridge1 : q11EdgeS002G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082F03LogP1_exact : (q11EdgeS002G016082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F03LogP1 := by
  have hBridge1 : q11EdgeS002G016082F03LogP1 = N3.frac (557662378271934706849) (328753948260016531109025) := rfl
  have hBridge2 : q11EdgeS002G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt4 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge8 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge10 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (557662378271934706849 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 1 * 328753948260016531109025 := rfl
  have hBridge15 : (q11EdgeS002G016082F03LogP0 * (q11EdgeS002G016082F03LogY ^ 2)) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (557662378271934706849 : Int) * 328753948260016531109025 = (557662378271934706849 : Int) * 328753948260016531109025 := rfl
  have hBridge19 : (q11EdgeS002G016082F03LogP0 * (q11EdgeS002G016082F03LogY ^ 2)) = q11EdgeS002G016082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 0 q11EdgeS002G016082F03LogP0 q11EdgeS002G016082F03LogP1 q11EdgeS002G016082F03LogP0_exact hBridge19
theorem q11EdgeS002G016082F03LogP2_exact : (q11EdgeS002G016082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F03LogP2 := by
  have hBridge1 : q11EdgeS002G016082F03LogP2 = N3.frac (310987328139910394638240938633051567508801) (108079158496549626362322170811370565596436450625) := rfl
  have hBridge2 : q11EdgeS002G016082F03LogP1 = N3.frac (557662378271934706849) (328753948260016531109025) := rfl
  have hBridge3 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt4 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge8 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge10 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge9.trans hBridge8
  have hInt11 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108079158496549626362322170811370565596436450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (557662378271934706849 : Int) * (557662378271934706849 : Int) * (108079158496549626362322170811370565596436450625 : Int) = (310987328139910394638240938633051567508801 : Int) * 328753948260016531109025 * 328753948260016531109025 := rfl
  have hBridge15 : (q11EdgeS002G016082F03LogP1 * (q11EdgeS002G016082F03LogY ^ 2)) = N3.frac (310987328139910394638240938633051567508801) (108079158496549626362322170811370565596436450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108079158496549626362322170811370565596436450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108079158496549626362322170811370565596436450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310987328139910394638240938633051567508801 : Int) * 108079158496549626362322170811370565596436450625 = (310987328139910394638240938633051567508801 : Int) * 108079158496549626362322170811370565596436450625 := rfl
  have hBridge19 : (q11EdgeS002G016082F03LogP1 * (q11EdgeS002G016082F03LogY ^ 2)) = q11EdgeS002G016082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 1 q11EdgeS002G016082F03LogP1 q11EdgeS002G016082F03LogP2 q11EdgeS002G016082F03LogP1_exact hBridge19
theorem q11EdgeS002G016082F03LogP3_exact : (q11EdgeS002G016082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F03LogP3 := by
  have hBridge1 : q11EdgeS002G016082F03LogP3 = N3.frac (173425933022936995292360193198137557585794978381583733162478049) (35531450080360801921993631673331919703735662368678845267616765904390625) := rfl
  have hBridge2 : q11EdgeS002G016082F03LogP2 = N3.frac (310987328139910394638240938633051567508801) (108079158496549626362322170811370565596436450625) := rfl
  have hBridge3 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt4 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge8 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge10 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge9.trans hBridge8
  have hInt11 : (108079158496549626362322170811370565596436450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35531450080360801921993631673331919703735662368678845267616765904390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310987328139910394638240938633051567508801 : Int) * (557662378271934706849 : Int) * (35531450080360801921993631673331919703735662368678845267616765904390625 : Int) = (173425933022936995292360193198137557585794978381583733162478049 : Int) * 108079158496549626362322170811370565596436450625 * 328753948260016531109025 := rfl
  have hBridge15 : (q11EdgeS002G016082F03LogP2 * (q11EdgeS002G016082F03LogY ^ 2)) = N3.frac (173425933022936995292360193198137557585794978381583733162478049) (35531450080360801921993631673331919703735662368678845267616765904390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35531450080360801921993631673331919703735662368678845267616765904390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35531450080360801921993631673331919703735662368678845267616765904390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173425933022936995292360193198137557585794978381583733162478049 : Int) * 35531450080360801921993631673331919703735662368678845267616765904390625 = (173425933022936995292360193198137557585794978381583733162478049 : Int) * 35531450080360801921993631673331919703735662368678845267616765904390625 := rfl
  have hBridge19 : (q11EdgeS002G016082F03LogP2 * (q11EdgeS002G016082F03LogY ^ 2)) = q11EdgeS002G016082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 2 q11EdgeS002G016082F03LogP2 q11EdgeS002G016082F03LogP3 q11EdgeS002G016082F03LogP2_exact hBridge19
theorem q11EdgeS002G016082F03LogP4_exact : (q11EdgeS002G016082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F03LogP4 := by
  have hBridge1 : q11EdgeS002G016082F03LogP4 = N3.frac (96713118263600303595519070779237677721058907159602589654317234116026029941212457601) (11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625) := rfl
  have hBridge2 : q11EdgeS002G016082F03LogP3 = N3.frac (173425933022936995292360193198137557585794978381583733162478049) (35531450080360801921993631673331919703735662368678845267616765904390625) := rfl
  have hBridge3 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt4 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge8 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge10 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge9.trans hBridge8
  have hInt11 : (35531450080360801921993631673331919703735662368678845267616765904390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173425933022936995292360193198137557585794978381583733162478049 : Int) * (557662378271934706849 : Int) * (11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625 : Int) = (96713118263600303595519070779237677721058907159602589654317234116026029941212457601 : Int) * 35531450080360801921993631673331919703735662368678845267616765904390625 * 328753948260016531109025 := rfl
  have hBridge15 : (q11EdgeS002G016082F03LogP3 * (q11EdgeS002G016082F03LogY ^ 2)) = N3.frac (96713118263600303595519070779237677721058907159602589654317234116026029941212457601) (11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96713118263600303595519070779237677721058907159602589654317234116026029941212457601 : Int) * 11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625 = (96713118263600303595519070779237677721058907159602589654317234116026029941212457601 : Int) * 11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625 := rfl
  have hBridge19 : (q11EdgeS002G016082F03LogP3 * (q11EdgeS002G016082F03LogY ^ 2)) = q11EdgeS002G016082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 3 q11EdgeS002G016082F03LogP3 q11EdgeS002G016082F03LogP4 q11EdgeS002G016082F03LogP3_exact hBridge19
theorem q11EdgeS002G016082F03LogP5_exact : (q11EdgeS002G016082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F03LogP5 := by
  have hBridge1 : q11EdgeS002G016082F03LogP5 = N3.frac (53933267540974229608063931620654875567464210731476897993891584216513801073505779413914741539354776809249) (3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625) := rfl
  have hBridge2 : q11EdgeS002G016082F03LogP4 = N3.frac (96713118263600303595519070779237677721058907159602589654317234116026029941212457601) (11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625) := rfl
  have hBridge3 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt4 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge8 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge10 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge9.trans hBridge8
  have hInt11 : (11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96713118263600303595519070779237677721058907159602589654317234116026029941212457601 : Int) * (557662378271934706849 : Int) * (3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625 : Int) = (53933267540974229608063931620654875567464210731476897993891584216513801073505779413914741539354776809249 : Int) * 11681104501322295291470297732611968058358936018219109141601025331376897716138145884148062890625 * 328753948260016531109025 := rfl
  have hBridge15 : (q11EdgeS002G016082F03LogP4 * (q11EdgeS002G016082F03LogY ^ 2)) = N3.frac (53933267540974229608063931620654875567464210731476897993891584216513801073505779413914741539354776809249) (3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53933267540974229608063931620654875567464210731476897993891584216513801073505779413914741539354776809249 : Int) * 3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625 = (53933267540974229608063931620654875567464210731476897993891584216513801073505779413914741539354776809249 : Int) * 3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625 := rfl
  have hBridge19 : (q11EdgeS002G016082F03LogP4 * (q11EdgeS002G016082F03LogY ^ 2)) = q11EdgeS002G016082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 4 q11EdgeS002G016082F03LogP4 q11EdgeS002G016082F03LogP5 q11EdgeS002G016082F03LogP4_exact hBridge19
theorem q11EdgeS002G016082F03LogP6_exact : (q11EdgeS002G016082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F03LogP6 := by
  have hBridge1 : q11EdgeS002G016082F03LogP6 = N3.frac (30076554244876228618114454307936273237959356247249479054900340441153137323076061584393636681722129693089093962352950406846401) (1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625) := rfl
  have hBridge2 : q11EdgeS002G016082F03LogP5 = N3.frac (53933267540974229608063931620654875567464210731476897993891584216513801073505779413914741539354776809249) (3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625) := rfl
  have hBridge3 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hInt4 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge8 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge10 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge9.trans hBridge8
  have hInt11 : (3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53933267540974229608063931620654875567464210731476897993891584216513801073505779413914741539354776809249 : Int) * (557662378271934706849 : Int) * (1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625 : Int) = (30076554244876228618114454307936273237959356247249479054900340441153137323076061584393636681722129693089093962352950406846401 : Int) * 3840209224847556069448511657234036801358873330984247973215096674833988167043396957259055974915329495709387478525390625 * 328753948260016531109025 := rfl
  have hBridge15 : (q11EdgeS002G016082F03LogP5 * (q11EdgeS002G016082F03LogY ^ 2)) = N3.frac (30076554244876228618114454307936273237959356247249479054900340441153137323076061584393636681722129693089093962352950406846401) (1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30076554244876228618114454307936273237959356247249479054900340441153137323076061584393636681722129693089093962352950406846401 : Int) * 1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625 = (30076554244876228618114454307936273237959356247249479054900340441153137323076061584393636681722129693089093962352950406846401 : Int) * 1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625 := rfl
  have hBridge19 : (q11EdgeS002G016082F03LogP5 * (q11EdgeS002G016082F03LogY ^ 2)) = q11EdgeS002G016082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03LogY ^ 2) 5 q11EdgeS002G016082F03LogP5 q11EdgeS002G016082F03LogP6 q11EdgeS002G016082F03LogP5_exact hBridge19
def q11EdgeS002G016082F03LogPositive : QI := ⟨((1950618638593 : Rat) / 549755813888), ((975309319297 : Rat) / 274877906944)⟩
theorem q11EdgeS002G016082F03LogPositive_exact : logPos q11EdgeS002G016082F03LogArgument q11EdgeS002G016082F03LogK = q11EdgeS002G016082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082F03LogArgument q11EdgeS002G016082F03LogK q11EdgeS002G016082F03LogDown q11EdgeS002G016082F03LogUp q11EdgeS002G016082F03LogY q11EdgeS002G016082F03LogH0 q11EdgeS002G016082F03LogP6 q11EdgeS002G016082F03LogPositive
    q11EdgeS002G016082F03LogDown_exact q11EdgeS002G016082F03LogUp_exact q11EdgeS002G016082F03LogY_exact q11EdgeS002G016082F03LogH0_exact q11EdgeS002G016082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F03LogDown = N3.frac (298492783151) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G016082F03LogUp = N3.frac (1193971132605) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082F03LogY = N3.frac (23614876207) (573370690095) := rfl
  have hBridge7 : q11EdgeS002G016082F03LogH0 = N3.frac (42266210891673242880966252921709516428116740045965487463324294986175219763355168764110295686658066953168421835097694724) (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875) := rfl
  have hBridge8 : q11EdgeS002G016082F03LogP6 = N3.frac (30076554244876228618114454307936273237959356247249479054900340441153137323076061584393636681722129693089093962352950406846401) (1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (298492783151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298492783150 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (573370690095 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573370690094 rfl
  have hInt15 : (0 : Int) * 573370690095 ≤ (23614876207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23614876207 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G016082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23614876207 : Int) * (42266210891673242880966252921709516428116740045965487463324294986175219763355168764110295686658066953168421835097694724 : Int) * (24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 : Int) = (998111337945818717728262099290822293263809630329874476240813678794078591122652145338057817134596312636989948057387828658337031868 : Int) * 573370690095 * 42242301473323116763933628229574404814947606640826727705366063423173869837477366529849615724068624452803262263779296875 := rfl
  have hBridge21 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0) = N3.frac (998111337945818717728262099290822293263809630329874476240813678794078591122652145338057817134596312636989948057387828658337031868) (24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (998111337945818717728262099290822293263809630329874476240813678794078591122652145338057817134596312636989948057387828658337031868 : Int) * (24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 : Int) = (1996222675891637435456524198581644586527619260659748952481627357588157182245304290676115634269192625273979896114775657316674063736 : Int) * 1 * 24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) = N3.frac (1996222675891637435456524198581644586527619260659748952481627357588157182245304290676115634269192625273979896114775657316674063736) (24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (723871290671386117558956142516186391741638485206440309374907042983909121297836722357292262136245677591579646219436713002781609946139524469105296630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23614876207 : Int) * (30076554244876228618114454307936273237959356247249479054900340441153137323076061584393636681722129693089093962352950406846401 : Int) * (723871290671386117558956142516186391741638485206440309374907042983909121297836722357292262136245677591579646219436713002781609946139524469105296630859375 : Int) = (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007 : Int) * 573370690095 * 1262483944813171637360299733784714243122700660038593438864551423603073844000544756093550073700764893632785766088465500781662535578652587890625 := rfl
  have hBridge31 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) = N3.frac (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007) (723871290671386117558956142516186391741638485206440309374907042983909121297836722357292262136245677591579646219436713002781609946139524469105296630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (573370690095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23614876207 : Int) * (23614876207 : Int) * (328753948260016531109025 : Int) = (557662378271934706849 : Int) * 573370690095 * 573370690095 := rfl
  have hBridge36 : (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) = N3.frac (557662378271934706849) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G016082F03LogY ^ 2) = (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogY) := pow_two q11EdgeS002G016082F03LogY
  have hBridge38 : (q11EdgeS002G016082F03LogY ^ 2) = N3.frac (557662378271934706849) (328753948260016531109025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 328753948260016531109025 - (557662378271934706849 : Int) * 1) * (328753948260016531109025 : Int) = (328196285881744596402176 : Int) * 1 * 328753948260016531109025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2)) = N3.frac (328196285881744596402176) (328753948260016531109025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (723871290671386117558956142516186391741638485206440309374907042983909121297836722357292262136245677591579646219436713002781609946139524469105296630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (328753948260016531109025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (722643394283661804156028225949093481821018078254035470810977803037862307694797674381551756003099423683719790157153757158672332692101249420492800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (328196285881744596402176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007 : Int) * 328753948260016531109025 * (722643394283661804156028225949093481821018078254035470810977803037862307694797674381551756003099423683719790157153757158672332692101249420492800000000000 : Int) = (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007 : Int) * 723871290671386117558956142516186391741638485206440309374907042983909121297836722357292262136245677591579646219436713002781609946139524469105296630859375 * (328196285881744596402176 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))) = N3.frac (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007) (722643394283661804156028225949093481821018078254035470810977803037862307694797674381551756003099423683719790157153757158672332692101249420492800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (722643394283661804156028225949093481821018078254035470810977803037862307694797674381551756003099423683719790157153757158672332692101249420492800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (361321697141830902078014112974546740910509039127017735405488901518931153847398837190775878001549711841859895078576878579336166346050624710246400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007 : Int) * (361321697141830902078014112974546740910509039127017735405488901518931153847398837190775878001549711841859895078576878579336166346050624710246400000000000 : Int) = (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007 : Int) * 1 * 722643394283661804156028225949093481821018078254035470810977803037862307694797674381551756003099423683719790157153757158672332692101249420492800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2)))) = N3.frac (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007) (361321697141830902078014112974546740910509039127017735405488901518931153847398837190775878001549711841859895078576878579336166346050624710246400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G016082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G016082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G016082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G016082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1193971132605 : Int) * 274877906944 - (298492783151 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G016082F03LogUp - q11EdgeS002G016082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193971132604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (298492783151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1193971132604 : Int) = (1 : Int) * 1099511627776 * (298492783151 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G016082F03LogUp - q11EdgeS002G016082F03LogDown) / q11EdgeS002G016082F03LogDown) = N3.frac (1) (1193971132604) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (361321697141830902078014112974546740910509039127017735405488901518931153847398837190775878001549711841859895078576878579336166346050624710246400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1324846222853379974286051747573338050005199810132398363153459305569414230773795736366178219339015610086819615288115221457565943268852290604236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1996222675891637435456524198581644586527619260659748952481627357588157182245304290676115634269192625273979896114775657316674063736 : Int) * 361321697141830902078014112974546740910509039127017735405488901518931153847398837190775878001549711841859895078576878579336166346050624710246400000000000 - (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007 : Int) * 24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125) * (1324846222853379974286051747573338050005199810132398363153459305569414230773795736366178219339015610086819615288115221457565943268852290604236800000000000 : Int) = (109192144670092168490185307870397856998301231505187588799212157196773824495617543803917310048842843671139917045489193395074267504092786889005215264417897 : Int) * 24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 * 361321697141830902078014112974546740910509039127017735405488901518931153847398837190775878001549711841859895078576878579336166346050624710246400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))))) = N3.frac (109192144670092168490185307870397856998301231505187588799212157196773824495617543803917310048842843671139917045489193395074267504092786889005215264417897) (1324846222853379974286051747573338050005199810132398363153459305569414230773795736366178219339015610086819615288115221457565943268852290604236800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G016082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1324846222853379974286051747573338050005199810132398363153459305569414230773795736366178219339015610086819615288115221457565943268852290604236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2587590279010507762277444819479175878916405879164840553034100206190262169480069797590191834646514863450819561109600041909308482946977130086400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((109192144670092168490185307870397856998301231505187588799212157196773824495617543803917310048842843671139917045489193395074267504092786889005215264417897 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1324846222853379974286051747573338050005199810132398363153459305569414230773795736366178219339015610086819615288115221457565943268852290604236800000000000) * (2587590279010507762277444819479175878916405879164840553034100206190262169480069797590191834646514863450819561109600041909308482946977130086400000000000000000000 : Int) = (9181170439261052192660800098285990560641502278716268515232169038396685897683914493565424209542419190267946718017549098275105058822927190293234778378575744796269 : Int) * 1324846222853379974286051747573338050005199810132398363153459305569414230773795736366178219339015610086819615288115221457565943268852290604236800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))))) + ((q11EdgeS002G016082F03LogK : Rat) * L2.lo)) = N3.frac (9181170439261052192660800098285990560641502278716268515232169038396685897683914493565424209542419190267946718017549098275105058822927190293234778378575744796269) (2587590279010507762277444819479175878916405879164840553034100206190262169480069797590191834646514863450819561109600041909308482946977130086400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (361321697141830902078014112974546740910509039127017735405488901518931153847398837190775878001549711841859895078576878579336166346050624710246400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1996222675891637435456524198581644586527619260659748952481627357588157182245304290676115634269192625273979896114775657316674063736 : Int) * 361321697141830902078014112974546740910509039127017735405488901518931153847398837190775878001549711841859895078576878579336166346050624710246400000000000 + (710254105225872502853803516239272950159337251076208532126710896239987106214112558760564013397402352274697857342756042298888044878481007 : Int) * 24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125) * (794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000 : Int) = (65515286802055304219229247716077726755716210355913533980611199053381836054898469738293653371400964749165609175863866045715132810582258248510526623967169 : Int) * 24220497546960310691852887624768249576895399990919425665746395619538739763886103141163129584279790303641198241450407371992626953125 * 361321697141830902078014112974546740910509039127017735405488901518931153847398837190775878001549711841859895078576878579336166346050624710246400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))))) = N3.frac (65515286802055304219229247716077726755716210355913533980611199053381836054898469738293653371400964749165609175863866045715132810582258248510526623967169) (794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193971132604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((65515286802055304219229247716077726755716210355913533980611199053381836054898469738293653371400964749165609175863866045715132810582258248510526623967169 : Int) * 1193971132604 + (1 : Int) * 794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000) * (794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000 : Int) = (65515286802721072186314321371319373386062083965589896093723759886696932353239567631995705050506107232144756536298277925172938962701206338858046623967169 : Int) * 794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000 * 1193971132604 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))))) + ((q11EdgeS002G016082F03LogUp - q11EdgeS002G016082F03LogDown) / q11EdgeS002G016082F03LogDown)) = N3.frac (65515286802721072186314321371319373386062083965589896093723759886696932353239567631995705050506107232144756536298277925172938962701206338858046623967169) (794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G016082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7762770837031523286832334458437527636749217637494521659102300618570786508440209392770575503939544590352458683328800125727925448840931390259200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((65515286802721072186314321371319373386062083965589896093723759886696932353239567631995705050506107232144756536298277925172938962701206338858046623967169 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000) * (7762770837031523286832334458437527636749217637494521659102300618570786508440209392770575503939544590352458683328800125727925448840931390259200000000000000000000 : Int) = (27543511317789658248843510405381807610732509768816748484800140562446208403455351090719256629735868784071021218183719645590831165786260866483489640752162660871353 : Int) * 794907733712027984571631048544002830003119886079439017892075583341648538464277441819706931603409366052091769172869132874539565961311374362542080000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))))) + ((q11EdgeS002G016082F03LogUp - q11EdgeS002G016082F03LogDown) / q11EdgeS002G016082F03LogDown)) + ((q11EdgeS002G016082F03LogK : Rat) * L2.hi)) = N3.frac (27543511317789658248843510405381807610732509768816748484800140562446208403455351090719256629735868784071021218183719645590831165786260866483489640752162660871353) (7762770837031523286832334458437527636749217637494521659102300618570786508440209392770575503939544590352458683328800125727925448840931390259200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2587590279010507762277444819479175878916405879164840553034100206190262169480069797590191834646514863450819561109600041909308482946977130086400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901237277186 : Int) * 2587590279010507762277444819479175878916405879164840553034100206190262169480069797590191834646514863450819561109600041909308482946977130086400000000000000000000 ≤ (9181170439261052192660800098285990560641502278716268515232169038396685897683914493565424209542419190267946718017549098275105058822927190293234778378575744796269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897086160393686846668868416461313115052548053033310559549188236295846707724113330163851339296060921308672354719642323611533360765021006692027125457289681567744 rfl
  have hInt114 : (9181170439261052192660800098285990560641502278716268515232169038396685897683914493565424209542419190267946718017549098275105058822927190293234778378575744796269 : Int) * 1099511627776 < ((3901237277186 : Int)+1) * 2587590279010507762277444819479175878916405879164840553034100206190262169480069797590191834646514863450819561109600041909308482946977130086400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1690504118616820915608576403017862763863857826131529993484911969894415461755956467426340495350453942142147206389957718297775122181956123394372874542710318432255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))))) + ((q11EdgeS002G016082F03LogK : Rat) * L2.lo))) = N3.frac (3901237277186) 1099511627776 := root129_rdn_cert (3901237277186 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7762770837031523286832334458437527636749217637494521659102300618570786508440209392770575503939544590352458683328800125727925448840931390259200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901237277188 : Int)-1) * 7762770837031523286832334458437527636749217637494521659102300618570786508440209392770575503939544590352458683328800125727925448840931390259200000000000000000000 < (27543511317789658248843510405381807610732509768816748484800140562446208403455351090719256629735868784071021218183719645590831165786260866483489640752162660871353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2077150355912502489608380922186567581920093988927063968193772514166134853884282429455482184073177195252765791449451948123362191949993755373432246988799557500927 rfl
  have hInt118 : (27543511317789658248843510405381807610732509768816748484800140562446208403455351090719256629735868784071021218183719645590831165786260866483489640752162660871353 : Int) * 1099511627776 ≤ (3901237277188 : Int) * 7762770837031523286832334458437527636749217637494521659102300618570786508440209392770575503939544590352458683328800125727925448840931390259200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5685620481119020797223953536250960054829123648567457690908528104404651654555926963315093319866367395099692891879348177604563256890937634885767753011200442499072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))))) + ((q11EdgeS002G016082F03LogUp - q11EdgeS002G016082F03LogDown) / q11EdgeS002G016082F03LogDown)) + ((q11EdgeS002G016082F03LogK : Rat) * L2.hi))) = N3.frac (3901237277188) 1099511627776 := root129_rup_cert (3901237277188 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G016082F03LogPositive.lo = N3.frac (1950618638593) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G016082F03LogPositive.hi = N3.frac (975309319297) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901237277186 : Int) * 549755813888 = (1950618638593 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))))) + ((q11EdgeS002G016082F03LogK : Rat) * L2.lo))) = q11EdgeS002G016082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901237277188 : Int) * 274877906944 = (975309319297 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082F03LogY * q11EdgeS002G016082F03LogP6) / ((1 : Rat) - (q11EdgeS002G016082F03LogY ^ 2))))) + ((q11EdgeS002G016082F03LogUp - q11EdgeS002G016082F03LogDown) / q11EdgeS002G016082F03LogDown)) + ((q11EdgeS002G016082F03LogK : Rat) * L2.hi))) = q11EdgeS002G016082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G016082F03LogValue : QI := ⟨((1950618638593 : Rat) / 549755813888), ((975309319297 : Rat) / 274877906944)⟩
theorem q11EdgeS002G016082F03LogValue_exact : logI q11EdgeS002G016082F03LogArgument = q11EdgeS002G016082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082F03LogArgument q11EdgeS002G016082F03LogK q11EdgeS002G016082F03LogPositive q11EdgeS002G016082F03LogValue q11EdgeS002G016082F03LogK_exact q11EdgeS002G016082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F03LogArgument = N3.frac (214430548575475002210589554602624776999081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (214430548575475002210589554602624776999081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214430548575475002210589554602624776999080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F03LogPositive.lo = N3.frac (1950618638593) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G016082F03LogPositive.hi = N3.frac (975309319297) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G016082F03LogValue.lo = N3.frac (1950618638593) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G016082F03LogValue.hi = N3.frac (975309319297) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1950618638593 : Int) * 549755813888 = (1950618638593 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G016082F03LogPositive.lo = q11EdgeS002G016082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (975309319297 : Int) * 274877906944 = (975309319297 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G016082F03LogPositive.hi = q11EdgeS002G016082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082F03AtanMagnitude : Rat := ((462876402941649225741 : Rat) / 13265902731250000000)
def q11EdgeS002G016082F03AtanReduced : Rat := ((13265902731250000000 : Rat) / 462876402941649225741)
def q11EdgeS002G016082F03AtanRatio : Rat := ((13265902731250000000 : Rat) / 462876402941649225741)
def q11EdgeS002G016082F03AtanDown : Rat := ((31511682629 : Rat) / 1099511627776)
def q11EdgeS002G016082F03AtanUp : Rat := ((15755841315 : Rat) / 549755813888)
def q11EdgeS002G016082F03AtanIndex : Nat := 0
theorem q11EdgeS002G016082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082F03AtanArgument = q11EdgeS002G016082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082F03AtanArgument = N3.frac (462876402941649225741) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (462876402941649225741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462876402941649225741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082F03AtanMagnitude = N3.frac (462876402941649225741) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (462876402941649225741 : Int) * 13265902731250000000 = (462876402941649225741 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082F03AtanArgument = q11EdgeS002G016082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082F03AtanMagnitude = q11EdgeS002G016082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G016082F03AtanMagnitude = N3.frac (462876402941649225741) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (462876402941649225741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449610500210399225740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (462876402941649225741 : Int) = (13265902731250000000 : Int) * 1 * (462876402941649225741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082F03AtanMagnitude) = N3.frac (13265902731250000000) (462876402941649225741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082F03AtanReduced = N3.frac (13265902731250000000) (462876402941649225741) := rfl
  have hInt14 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 462876402941649225741 = (13265902731250000000 : Int) * 462876402941649225741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082F03AtanMagnitude) = q11EdgeS002G016082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082F03AtanIndex_exact : atIdx q11EdgeS002G016082F03AtanReduced = q11EdgeS002G016082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G016082F03AtanReduced = N3.frac (13265902731250000000) (462876402941649225741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (462876402941649225741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462876402941649225740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 462876402941649225741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356749181091649225740 rfl
  have hBridge13 : q11EdgeS002G016082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082F03AtanIndex]
theorem q11EdgeS002G016082F03AtanRatio_exact : (q11EdgeS002G016082F03AtanReduced - (q11EdgeS002G016082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082F03AtanReduced * ((q11EdgeS002G016082F03AtanIndex : Rat) / 4)) = q11EdgeS002G016082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G016082F03AtanReduced = N3.frac (13265902731250000000) (462876402941649225741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 462876402941649225741) * (462876402941649225741 : Int) = (13265902731250000000 : Int) * 462876402941649225741 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082F03AtanReduced - ((q11EdgeS002G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (462876402941649225741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 462876402941649225741 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082F03AtanReduced * ((q11EdgeS002G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082F03AtanReduced * ((q11EdgeS002G016082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (462876402941649225741 : Int) = (13265902731250000000 : Int) * 462876402941649225741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F03AtanReduced - ((q11EdgeS002G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F03AtanReduced * ((q11EdgeS002G016082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (462876402941649225741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082F03AtanRatio = N3.frac (13265902731250000000) (462876402941649225741) := rfl
  have hInt35 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (462876402941649225741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 462876402941649225741 = (13265902731250000000 : Int) * 462876402941649225741 := rfl
  have hBridge38 : ((q11EdgeS002G016082F03AtanReduced - ((q11EdgeS002G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F03AtanReduced * ((q11EdgeS002G016082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082F03AtanDown_exact : rdn q11EdgeS002G016082F03AtanRatio = q11EdgeS002G016082F03AtanDown := by
  have hBridge1 : q11EdgeS002G016082F03AtanRatio = N3.frac (13265902731250000000) (462876402941649225741) := rfl
  have hInt2 : 0 < (462876402941649225741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31511682629 : Int) * 462876402941649225741 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4399355806030646911 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((31511682629 : Int)+1) * 462876402941649225741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458477047135618578829 rfl
  have hBridge5 : (rdn q11EdgeS002G016082F03AtanRatio) = N3.frac (31511682629) 1099511627776 := root129_rdn_cert (31511682629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31511682629 : Int) * 1099511627776 = (31511682629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082F03AtanRatio) = q11EdgeS002G016082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082F03AtanUp_exact : rup q11EdgeS002G016082F03AtanRatio = q11EdgeS002G016082F03AtanUp := by
  have hBridge1 : q11EdgeS002G016082F03AtanRatio = N3.frac (13265902731250000000) (462876402941649225741) := rfl
  have hInt2 : 0 < (462876402941649225741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31511682630 : Int)-1) * 462876402941649225741 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4399355806030646910 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (31511682630 : Int) * 462876402941649225741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458477047135618578830 rfl
  have hBridge5 : (rup q11EdgeS002G016082F03AtanRatio) = N3.frac (31511682630) 1099511627776 := root129_rup_cert (31511682630 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F03AtanUp = N3.frac (15755841315) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31511682630 : Int) * 549755813888 = (15755841315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082F03AtanRatio) = q11EdgeS002G016082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082F03AtanH0 : Rat := ((1277863896112805417948189944735706814252734352041347404930117977366703963384969770975377788245545664842634335110356303469499 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G016082F03AtanH1 : Rat := ((352264271755864928297760342687648996153488599578989550535112960691090647008422289159582315046320781 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G016082F03AtanH2 : Rat := ((174815300761631580066509773610961125254572380150561808482452126140424529899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G016082F03AtanH3 : Rat := ((144596289828012298127949376087384572401903048025295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G016082F03AtanH4 : Rat := ((13289247140481923538603167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G016082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F03AtanP1 : Rat := ((992986142110820351641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G016082F03AtanP2 : Rat := ((986021478424130310874441068381834891392881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G016082F03AtanP3 : Rat := ((979105663898784644065012698489548617082612579976064116704067721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G016082F03AtanP4 : Rat := ((972238355913707676165918229941961839510040848379558745250527622758829228776297480161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G016082F03AtanP5 : Rat := ((965419214250919266753005291562325583828119138370730924076378912772801442114328265539851051739464241294201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G016082F03AtanP6 : Rat := ((958647901078679839450800382923128760737852265794679051836584746752755810792582269475750008033044902362216849899710627754133841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G016082F03AtanH6_exact : hsum (-q11EdgeS002G016082F03AtanDown ^ 2) 6 0 = q11EdgeS002G016082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge8 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (-992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082F03AtanH5_exact : hsum (-q11EdgeS002G016082F03AtanDown ^ 2) 5 1 = q11EdgeS002G016082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge8 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (-992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-992986142110820351641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH6)) = q11EdgeS002G016082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F03AtanDown ^ 2) 5 0 q11EdgeS002G016082F03AtanH6 q11EdgeS002G016082F03AtanH5 q11EdgeS002G016082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6da4624cea007771 : q11EdgeS002G016082F03AtanH4 = N3.frac (13289247140481923538603167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanH4_exact : hsum (-q11EdgeS002G016082F03AtanDown ^ 2) 4 2 = q11EdgeS002G016082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge8 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (-992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F03AtanH4 = N3.frac (13289247140481923538603167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6da4624cea007771
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-992986142110820351641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-992986142110820351641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH5) = N3.frac (-992986142110820351641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-992986142110820351641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289247140481923538603167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH5)) = N3.frac (13289247140481923538603167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289247140481923538603167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289247140481923538603167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH5)) = q11EdgeS002G016082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F03AtanDown ^ 2) 4 1 q11EdgeS002G016082F03AtanH5 q11EdgeS002G016082F03AtanH4 q11EdgeS002G016082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0a4313bff6a5d89c : q11EdgeS002G016082F03AtanH3 = N3.frac (144596289828012298127949376087384572401903048025295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanH3_exact : hsum (-q11EdgeS002G016082F03AtanDown ^ 2) 3 3 = q11EdgeS002G016082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge8 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (-992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F03AtanH3 = N3.frac (144596289828012298127949376087384572401903048025295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a4313bff6a5d89c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F03AtanH4 = N3.frac (13289247140481923538603167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6da4624cea007771
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-992986142110820351641 : Int) * (13289247140481923538603167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13196038249584396316488907361063792004896247047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH4) = N3.frac (-13196038249584396316488907361063792004896247047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13196038249584396316488907361063792004896247047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144596289828012298127949376087384572401903048025295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH4)) = N3.frac (144596289828012298127949376087384572401903048025295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144596289828012298127949376087384572401903048025295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144596289828012298127949376087384572401903048025295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH4)) = q11EdgeS002G016082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F03AtanDown ^ 2) 3 2 q11EdgeS002G016082F03AtanH4 q11EdgeS002G016082F03AtanH3 q11EdgeS002G016082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_601a034c838bba02 : q11EdgeS002G016082F03AtanH2 = N3.frac (174815300761631580066509773610961125254572380150561808482452126140424529899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanH2_exact : hsum (-q11EdgeS002G016082F03AtanDown ^ 2) 2 4 = q11EdgeS002G016082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge8 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (-992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F03AtanH2 = N3.frac (174815300761631580066509773610961125254572380150561808482452126140424529899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_601a034c838bba02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F03AtanH3 = N3.frac (144596289828012298127949376087384572401903048025295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a4313bff6a5d89c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-992986142110820351641 : Int) * (144596289828012298127949376087384572401903048025295 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-20511730285693712447335792517561562469705128024893674317377557508965585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH3) = N3.frac (-20511730285693712447335792517561562469705128024893674317377557508965585) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-20511730285693712447335792517561562469705128024893674317377557508965585 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174815300761631580066509773610961125254572380150561808482452126140424529899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH3)) = N3.frac (174815300761631580066509773610961125254572380150561808482452126140424529899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174815300761631580066509773610961125254572380150561808482452126140424529899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174815300761631580066509773610961125254572380150561808482452126140424529899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH3)) = q11EdgeS002G016082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F03AtanDown ^ 2) 2 3 q11EdgeS002G016082F03AtanH3 q11EdgeS002G016082F03AtanH2 q11EdgeS002G016082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dd04b8f480f765cf : q11EdgeS002G016082F03AtanH1 = N3.frac (352264271755864928297760342687648996153488599578989550535112960691090647008422289159582315046320781) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanH1_exact : hsum (-q11EdgeS002G016082F03AtanDown ^ 2) 1 5 = q11EdgeS002G016082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge8 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (-992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F03AtanH1 = N3.frac (352264271755864928297760342687648996153488599578989550535112960691090647008422289159582315046320781) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd04b8f480f765cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F03AtanH2 = N3.frac (174815300761631580066509773610961125254572380150561808482452126140424529899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_601a034c838bba02
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-992986142110820351641 : Int) * (174815300761631580066509773610961125254572380150561808482452126140424529899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-173589171085235297418238830327102755957646609858156506148904599575607745383401594206429298214259 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH2) = N3.frac (-173589171085235297418238830327102755957646609858156506148904599575607745383401594206429298214259) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-173589171085235297418238830327102755957646609858156506148904599575607745383401594206429298214259 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352264271755864928297760342687648996153488599578989550535112960691090647008422289159582315046320781 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH2)) = N3.frac (352264271755864928297760342687648996153488599578989550535112960691090647008422289159582315046320781) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352264271755864928297760342687648996153488599578989550535112960691090647008422289159582315046320781 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352264271755864928297760342687648996153488599578989550535112960691090647008422289159582315046320781 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH2)) = q11EdgeS002G016082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F03AtanDown ^ 2) 1 4 q11EdgeS002G016082F03AtanH2 q11EdgeS002G016082F03AtanH1 q11EdgeS002G016082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5ac46e9f569bf6b8 : q11EdgeS002G016082F03AtanH0 = N3.frac (1277863896112805417948189944735706814252734352041347404930117977366703963384969770975377788245545664842634335110356303469499) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanH0_exact : hsum (-q11EdgeS002G016082F03AtanDown ^ 2) 0 6 = q11EdgeS002G016082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge8 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (-992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F03AtanH0 = N3.frac (1277863896112805417948189944735706814252734352041347404930117977366703963384969770975377788245545664842634335110356303469499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ac46e9f569bf6b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F03AtanH1 = N3.frac (352264271755864928297760342687648996153488599578989550535112960691090647008422289159582315046320781) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd04b8f480f765cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-992986142110820351641 : Int) * (352264271755864928297760342687648996153488599578989550535112960691090647008422289159582315046320781 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-349793540214333931490045405784063540470015409118233921058404120916609513366620366296661628122561718137735016153705751621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH1) = N3.frac (-349793540214333931490045405784063540470015409118233921058404120916609513366620366296661628122561718137735016153705751621) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-349793540214333931490045405784063540470015409118233921058404120916609513366620366296661628122561718137735016153705751621 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277863896112805417948189944735706814252734352041347404930117977366703963384969770975377788245545664842634335110356303469499 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH1)) = N3.frac (1277863896112805417948189944735706814252734352041347404930117977366703963384969770975377788245545664842634335110356303469499) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277863896112805417948189944735706814252734352041347404930117977366703963384969770975377788245545664842634335110356303469499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277863896112805417948189944735706814252734352041347404930117977366703963384969770975377788245545664842634335110356303469499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F03AtanDown ^ 2)) * q11EdgeS002G016082F03AtanH1)) = q11EdgeS002G016082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F03AtanDown ^ 2) 0 5 q11EdgeS002G016082F03AtanH1 q11EdgeS002G016082F03AtanH0 q11EdgeS002G016082F03AtanH1_exact hBridge33
theorem q11EdgeS002G016082F03AtanP0_exact : (q11EdgeS002G016082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_87f58983d202ab1d : q11EdgeS002G016082F03AtanP1 = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanP1_exact : (q11EdgeS002G016082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G016082F03AtanP1 = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87f58983d202ab1d
  have hBridge2 : q11EdgeS002G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge10 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (992986142110820351641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F03AtanP0 * (q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (992986142110820351641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (992986142110820351641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F03AtanP0 * (q11EdgeS002G016082F03AtanDown ^ 2)) = q11EdgeS002G016082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03AtanDown ^ 2) 0 q11EdgeS002G016082F03AtanP0 q11EdgeS002G016082F03AtanP1 q11EdgeS002G016082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d451d0cee9bd1de7 : q11EdgeS002G016082F03AtanP2 = N3.frac (986021478424130310874441068381834891392881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanP2_exact : (q11EdgeS002G016082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G016082F03AtanP2 = N3.frac (986021478424130310874441068381834891392881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d451d0cee9bd1de7
  have hBridge2 : q11EdgeS002G016082F03AtanP1 = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87f58983d202ab1d
  have hBridge3 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge10 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (992986142110820351641 : Int) * (992986142110820351641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (986021478424130310874441068381834891392881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F03AtanP1 * (q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (986021478424130310874441068381834891392881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (986021478424130310874441068381834891392881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (986021478424130310874441068381834891392881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F03AtanP1 * (q11EdgeS002G016082F03AtanDown ^ 2)) = q11EdgeS002G016082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03AtanDown ^ 2) 1 q11EdgeS002G016082F03AtanP1 q11EdgeS002G016082F03AtanP2 q11EdgeS002G016082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1bfd2afb16d10db7 : q11EdgeS002G016082F03AtanP3 = N3.frac (979105663898784644065012698489548617082612579976064116704067721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanP3_exact : (q11EdgeS002G016082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G016082F03AtanP3 = N3.frac (979105663898784644065012698489548617082612579976064116704067721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1bfd2afb16d10db7
  have hBridge2 : q11EdgeS002G016082F03AtanP2 = N3.frac (986021478424130310874441068381834891392881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d451d0cee9bd1de7
  have hBridge3 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge10 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (986021478424130310874441068381834891392881 : Int) * (992986142110820351641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (979105663898784644065012698489548617082612579976064116704067721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F03AtanP2 * (q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (979105663898784644065012698489548617082612579976064116704067721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (979105663898784644065012698489548617082612579976064116704067721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (979105663898784644065012698489548617082612579976064116704067721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F03AtanP2 * (q11EdgeS002G016082F03AtanDown ^ 2)) = q11EdgeS002G016082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03AtanDown ^ 2) 2 q11EdgeS002G016082F03AtanP2 q11EdgeS002G016082F03AtanP3 q11EdgeS002G016082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0bddf8575bf4dd02 : q11EdgeS002G016082F03AtanP4 = N3.frac (972238355913707676165918229941961839510040848379558745250527622758829228776297480161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanP4_exact : (q11EdgeS002G016082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G016082F03AtanP4 = N3.frac (972238355913707676165918229941961839510040848379558745250527622758829228776297480161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bddf8575bf4dd02
  have hBridge2 : q11EdgeS002G016082F03AtanP3 = N3.frac (979105663898784644065012698489548617082612579976064116704067721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1bfd2afb16d10db7
  have hBridge3 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge10 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (979105663898784644065012698489548617082612579976064116704067721 : Int) * (992986142110820351641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (972238355913707676165918229941961839510040848379558745250527622758829228776297480161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F03AtanP3 * (q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (972238355913707676165918229941961839510040848379558745250527622758829228776297480161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (972238355913707676165918229941961839510040848379558745250527622758829228776297480161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (972238355913707676165918229941961839510040848379558745250527622758829228776297480161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F03AtanP3 * (q11EdgeS002G016082F03AtanDown ^ 2)) = q11EdgeS002G016082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03AtanDown ^ 2) 3 q11EdgeS002G016082F03AtanP3 q11EdgeS002G016082F03AtanP4 q11EdgeS002G016082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a02f75cc3b86812 : q11EdgeS002G016082F03AtanP5 = N3.frac (965419214250919266753005291562325583828119138370730924076378912772801442114328265539851051739464241294201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanP5_exact : (q11EdgeS002G016082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G016082F03AtanP5 = N3.frac (965419214250919266753005291562325583828119138370730924076378912772801442114328265539851051739464241294201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a02f75cc3b86812
  have hBridge2 : q11EdgeS002G016082F03AtanP4 = N3.frac (972238355913707676165918229941961839510040848379558745250527622758829228776297480161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bddf8575bf4dd02
  have hBridge3 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge10 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (972238355913707676165918229941961839510040848379558745250527622758829228776297480161 : Int) * (992986142110820351641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (965419214250919266753005291562325583828119138370730924076378912772801442114328265539851051739464241294201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F03AtanP4 * (q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (965419214250919266753005291562325583828119138370730924076378912772801442114328265539851051739464241294201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (965419214250919266753005291562325583828119138370730924076378912772801442114328265539851051739464241294201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (965419214250919266753005291562325583828119138370730924076378912772801442114328265539851051739464241294201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F03AtanP4 * (q11EdgeS002G016082F03AtanDown ^ 2)) = q11EdgeS002G016082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03AtanDown ^ 2) 4 q11EdgeS002G016082F03AtanP4 q11EdgeS002G016082F03AtanP5 q11EdgeS002G016082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_90bcee91cac04d48 : q11EdgeS002G016082F03AtanP6 = N3.frac (958647901078679839450800382923128760737852265794679051836584746752755810792582269475750008033044902362216849899710627754133841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanP6_exact : (q11EdgeS002G016082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G016082F03AtanP6 = N3.frac (958647901078679839450800382923128760737852265794679051836584746752755810792582269475750008033044902362216849899710627754133841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90bcee91cac04d48
  have hBridge2 : q11EdgeS002G016082F03AtanP5 = N3.frac (965419214250919266753005291562325583828119138370730924076378912772801442114328265539851051739464241294201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a02f75cc3b86812
  have hBridge3 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31511682629 : Int) * (31511682629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (992986142110820351641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F03AtanDown ^ 2) = (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanDown) := pow_two q11EdgeS002G016082F03AtanDown
  have hBridge10 : (q11EdgeS002G016082F03AtanDown ^ 2) = N3.frac (992986142110820351641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (965419214250919266753005291562325583828119138370730924076378912772801442114328265539851051739464241294201 : Int) * (992986142110820351641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (958647901078679839450800382923128760737852265794679051836584746752755810792582269475750008033044902362216849899710627754133841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F03AtanP5 * (q11EdgeS002G016082F03AtanDown ^ 2)) = N3.frac (958647901078679839450800382923128760737852265794679051836584746752755810792582269475750008033044902362216849899710627754133841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (958647901078679839450800382923128760737852265794679051836584746752755810792582269475750008033044902362216849899710627754133841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (958647901078679839450800382923128760737852265794679051836584746752755810792582269475750008033044902362216849899710627754133841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F03AtanP5 * (q11EdgeS002G016082F03AtanDown ^ 2)) = q11EdgeS002G016082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F03AtanDown ^ 2) 5 q11EdgeS002G016082F03AtanP5 q11EdgeS002G016082F03AtanP6 q11EdgeS002G016082F03AtanP5_exact hBridge19
def q11EdgeS002G016082F03AtanSeries : QI := ⟨((632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Rat) / (6435 * 2 ^ 520)), ((632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G016082F03AtanShifted : QI := ⟨((632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Rat) / (6435 * 2 ^ 520)), ((632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G016082F03AtanPositive : QI := ⟨((649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401 : Rat) / (122737884521484375 * 2 ^ 520)), ((649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G016082F03AtanValue : QI := ⟨((26493840109 : Rat) / 17179869184), ((847802883489 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9bb99746274d698a : q11EdgeS002G016082F03AtanSeries.lo = N3.frac (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e66f3b05558cfafe : q11EdgeS002G016082F03AtanSeries.hi = N3.frac (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanSeries_exact : atser q11EdgeS002G016082F03AtanRatio = q11EdgeS002G016082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082F03AtanRatio q11EdgeS002G016082F03AtanDown q11EdgeS002G016082F03AtanUp q11EdgeS002G016082F03AtanH0 q11EdgeS002G016082F03AtanP6 q11EdgeS002G016082F03AtanSeries
    q11EdgeS002G016082F03AtanDown_exact q11EdgeS002G016082F03AtanUp_exact q11EdgeS002G016082F03AtanH0_exact q11EdgeS002G016082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F03AtanDown = N3.frac (31511682629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082F03AtanUp = N3.frac (15755841315) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082F03AtanH0 = N3.frac (1277863896112805417948189944735706814252734352041347404930117977366703963384969770975377788245545664842634335110356303469499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ac46e9f569bf6b8
  have hBridge7 : q11EdgeS002G016082F03AtanP6 = N3.frac (958647901078679839450800382923128760737852265794679051836584746752755810792582269475750008033044902362216849899710627754133841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90bcee91cac04d48
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (31511682629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31511682629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (31511682629 : Int) * (1277863896112805417948189944735706814252734352041347404930117977366703963384969770975377788245545664842634335110356303469499 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (40267641537364151113215061903520642414724818696972897709690627626306980445983603971734920636569601713447896396295979526040464069632871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanH0) = N3.frac (40267641537364151113215061903520642414724818696972897709690627626306980445983603971734920636569601713447896396295979526040464069632871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31511682629 : Int) * (958647901078679839450800382923128760737852265794679051836584746752755810792582269475750008033044902362216849899710627754133841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30208608411748345859074295326705304812073276466810478758389098110935179440831425423092388464881511507744469774915811780726624640380747989 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanP6) = N3.frac (30208608411748345859074295326705304812073276466810478758389098110935179440831425423092388464881511507744469774915811780726624640380747989) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30208608411748345859074295326705304812073276466810478758389098110935179440831425423092388464881511507744469774915811780726624640380747989 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (30208608411748345859074295326705304812073276466810478758389098110935179440831425423092388464881511507744469774915811780726624640380747989 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanP6) / (13 : Rat)) = N3.frac (30208608411748345859074295326705304812073276466810478758389098110935179440831425423092388464881511507744469774915811780726624640380747989) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((40267641537364151113215061903520642414724818696972897709690627626306980445983603971734920636569601713447896396295979526040464069632871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (30208608411748345859074295326705304812073276466810478758389098110935179440831425423092388464881511507744469774915811780726624640380747989 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanH0) - ((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanP6) / (13 : Rat))) = N3.frac (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((40267641537364151113215061903520642414724818696972897709690627626306980445983603971734920636569601713447896396295979526040464069632871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (30208608411748345859074295326705304812073276466810478758389098110935179440831425423092388464881511507744469774915811780726624640380747989 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (632847690143578556041301291577668392052788940547156838381810818809927965104395554877821867533730472679574852862710125268321441756460547943603865827591482301403 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanH0) + ((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanP6) / (13 : Rat))) = N3.frac (632847690143578556041301291577668392052788940547156838381810818809927965104395554877821867533730472679574852862710125268321441756460547943603865827591482301403) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15755841315 : Int) * 1099511627776 - (31511682629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G016082F03AtanUp - q11EdgeS002G016082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((632847690143578556041301291577668392052788940547156838381810818809927965104395554877821867533730472679574852862710125268321441756460547943603865827591482301403 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanH0) + ((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F03AtanUp - q11EdgeS002G016082F03AtanDown)) = N3.frac (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082F03AtanSeries.lo = N3.frac (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bb99746274d698a
  have hBridge52 : q11EdgeS002G016082F03AtanSeries.hi = N3.frac (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e66f3b05558cfafe
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanH0) - ((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanP6) / (13 : Rat))) = q11EdgeS002G016082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanH0) + ((q11EdgeS002G016082F03AtanDown * q11EdgeS002G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F03AtanUp - q11EdgeS002G016082F03AtanDown)) = q11EdgeS002G016082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_35fedf796a4768f1 : q11EdgeS002G016082F03AtanShifted.lo = N3.frac (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e23b3ad69de008f9 : q11EdgeS002G016082F03AtanShifted.hi = N3.frac (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanShifted_exact : atanS q11EdgeS002G016082F03AtanReduced = q11EdgeS002G016082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082F03AtanReduced q11EdgeS002G016082F03AtanRatio q11EdgeS002G016082F03AtanIndex q11EdgeS002G016082F03AtanSeries q11EdgeS002G016082F03AtanShifted
    q11EdgeS002G016082F03AtanIndex_exact q11EdgeS002G016082F03AtanRatio_exact q11EdgeS002G016082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F03AtanSeries.lo = N3.frac (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bb99746274d698a
  have hBridge5 : q11EdgeS002G016082F03AtanSeries.hi = N3.frac (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e66f3b05558cfafe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082F03AtanSeries.lo) = N3.frac (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082F03AtanSeries.hi) = N3.frac (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082F03AtanShifted.lo = N3.frac (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35fedf796a4768f1
  have hBridge17 : q11EdgeS002G016082F03AtanShifted.hi = N3.frac (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e23b3ad69de008f9
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082F03AtanSeries.lo) = q11EdgeS002G016082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082F03AtanSeries.hi) = q11EdgeS002G016082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9a8ed376a189b101 : q11EdgeS002G016082F03AtanPositive.lo = N3.frac (649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab103c786b46192c : q11EdgeS002G016082F03AtanPositive.hi = N3.frac (649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F03AtanPositive_exact : atanP q11EdgeS002G016082F03AtanMagnitude = q11EdgeS002G016082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082F03AtanMagnitude q11EdgeS002G016082F03AtanReduced q11EdgeS002G016082F03AtanShifted q11EdgeS002G016082F03AtanPositive
    q11EdgeS002G016082F03AtanReduced_exact q11EdgeS002G016082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F03AtanMagnitude = N3.frac (462876402941649225741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (462876402941649225741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449610500210399225740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082F03AtanShifted.lo = N3.frac (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35fedf796a4768f1
  have hBridge24 : q11EdgeS002G016082F03AtanShifted.hi = N3.frac (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e23b3ad69de008f9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (632847690163667007962584701586608970226507965724649067429859908165706640139584822017127059299204642452788423697123611570087693374792755667100085943537459583963 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F03AtanShifted.hi) = N3.frac (649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (632847690143578556011394769250037529652305388173718586617858275107785591133590347747996039887307361510713388282477428875654416679293894280684507433614541792293 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F03AtanShifted.lo) = N3.frac (649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082F03AtanPositive.lo = N3.frac (649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a8ed376a189b101
  have hBridge46 : q11EdgeS002G016082F03AtanPositive.hi = N3.frac (649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab103c786b46192c
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F03AtanShifted.hi) = q11EdgeS002G016082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F03AtanShifted.lo) = q11EdgeS002G016082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082F03AtanValue_exact : atanI q11EdgeS002G016082F03AtanArgument = q11EdgeS002G016082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082F03AtanArgument q11EdgeS002G016082F03AtanMagnitude q11EdgeS002G016082F03AtanPositive q11EdgeS002G016082F03AtanValue
    q11EdgeS002G016082F03AtanMagnitude_exact q11EdgeS002G016082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F03AtanArgument = N3.frac (462876402941649225741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (462876402941649225741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462876402941649225741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F03AtanPositive.lo = N3.frac (649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a8ed376a189b101
  have hBridge10 : q11EdgeS002G016082F03AtanPositive.hi = N3.frac (649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab103c786b46192c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1695605766976 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115255840977794915789847517128345905640571723067587768661612250251624596562854070520258645739756482572062431316245297991520370834958347683598512031425946468587535535676850176 rfl
  have hInt13 : (649682901904177723564952475978904772437359438386487401557999673714149245043309575344459878341290987008109548920482588583407786899772347387766952096278924178026056104198312401 : Int) * 1099511627776 < ((1695605766976 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 306029530258438542880849996853366105249710108258154669744887348822347823034427544693218215142587382453256684930971683147365890082497102402364869469326744731412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G016082F03AtanPositive.lo) = N3.frac (1695605766976) 1099511627776 := root129_rdn_cert (1695605766976 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1695605766978 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115255843921020968345042198448199957667922949646473894463791771548114382770712998053455805720000209451987041629768952531958948269372545995422264936938077283696921888300204031 rfl
  have hInt17 : (649682901904560880380703119989332678938442314718887769184091128667323387399793567065971308039754561850192463532943437064540876558605075004841685420174728760602899073713794607 : Int) * 1099511627776 ≤ (1695605766978 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 306029527315212490325655315533512053222358881679268543942707827525858036826568617160021055162343655573332074617448028606927312648082904090541116563814613916303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G016082F03AtanPositive.hi) = N3.frac (1695605766978) 1099511627776 := root129_rup_cert (1695605766978 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082F03AtanValue.lo = N3.frac (26493840109) (17179869184) := rfl
  have hBridge20 : q11EdgeS002G016082F03AtanValue.hi = N3.frac (847802883489) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695605766976 : Int) * 17179869184 = (26493840109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082F03AtanPositive.lo) = q11EdgeS002G016082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695605766978 : Int) * 549755813888 = (847802883489 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082F03AtanPositive.hi) = q11EdgeS002G016082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082F03 : EV := ⟨⟨((1325356388123 : Rat) / 274877906944), ((5301425552499 : Rat) / 1099511627776)⟩, ⟨((1950618638593 : Rat) / 1099511627776), ((975309319297 : Rat) / 549755813888)⟩, ⟨((26493840109 : Rat) / 17179869184), ((847802883489 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G016082F03AtU_exact : edge q11EdgeS002G016082F03U q11EdgeS002G016082Y = q11EdgeS002G016082F03 := by
  refine q11Edge082_exact q11EdgeS002G016082F03U q11EdgeS002G016082Y q11EdgeS002G016082F03LogArgument q11EdgeS002G016082F03AtanArgument q11EdgeS002G016082F03LogValue q11EdgeS002G016082F03AtanValue q11EdgeS002G016082F03
    q11EdgeS002G016082F03LogArgument_exact q11EdgeS002G016082F03AtanArgument_exact q11EdgeS002G016082F03LogValue_exact q11EdgeS002G016082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F03U = N3.frac (462876402941649225741) (78554548910875045000) := rfl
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
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (462876402941649225741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462876402941649225741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082F03LogValue.lo = N3.frac (1950618638593) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G016082F03LogValue.hi = N3.frac (975309319297) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1950618638593 : Int) * (1099511627776 : Int) = (1950618638593 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.lo) = N3.frac (1950618638593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (975309319297 : Int) * (549755813888 : Int) = (975309319297 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.hi) = N3.frac (975309319297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082F03AtanValue.lo = N3.frac (26493840109) (17179869184) := rfl
  have hBridge37 : q11EdgeS002G016082F03AtanValue.hi = N3.frac (847802883489) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1950618638593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (851107010817 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.lo) - (1 : Rat)) = N3.frac (851107010817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (462876402941649225741 : Int) * (851107010817 : Int) * (86371639942205628676487249920000 : Int) = (393957351685392298192564961840397 : Int) * 78554548910875045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.lo) - (1 : Rat))) = N3.frac (393957351685392298192564961840397) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16869460926212036850876416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (26493840109 : Int) * (16869460926212036850876416 : Int) = (4393308823291048721328125 : Int) * 15710909782175009 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082F03AtanValue.lo) = N3.frac (4393308823291048721328125) (16869460926212036850876416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16869460926212036850876416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((393957351685392298192564961840397 : Int) * 16869460926212036850876416 + (4393308823291048721328125 : Int) * 86371639942205628676487249920000) * (86371639942205628676487249920000 : Int) = (416451092860642467645764961840397 : Int) * 86371639942205628676487249920000 * 16869460926212036850876416 := rfl
  have hBridge57 : ((q11EdgeS002G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F03AtanValue.lo)) = N3.frac (416451092860642467645764961840397) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((975309319297 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425553505409 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.hi) - (1 : Rat)) = N3.frac (425553505409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (462876402941649225741 : Int) * (425553505409 : Int) * (43185819971102814338243624960000 : Int) = (196978675842927587297753305533069 : Int) * 78554548910875045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.hi) - (1 : Rat))) = N3.frac (196978675842927587297753305533069) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (847802883489 : Int) * (539822749638785179228045312 : Int) = (140585882345479382866640625 : Int) * 15710909782175009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082F03AtanValue.hi) = N3.frac (140585882345479382866640625) (539822749638785179228045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((196978675842927587297753305533069 : Int) * 539822749638785179228045312 + (140585882345479382866640625 : Int) * 43185819971102814338243624960000) * (43185819971102814338243624960000 : Int) = (208225546430565937927084555533069 : Int) * 43185819971102814338243624960000 * 539822749638785179228045312 := rfl
  have hBridge77 : ((q11EdgeS002G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F03AtanValue.hi)) = N3.frac (208225546430565937927084555533069) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86371639942205628676487249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5301425552492 : Int) * 86371639942205628676487249920000 ≤ (416451092860642467645764961840397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51561971029830108911747383427072 rfl
  have hInt80 : (416451092860642467645764961840397 : Int) * 1099511627776 < ((5301425552492 : Int)+1) * 86371639942205628676487249920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34809668912375519764739866492927 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F03AtanValue.lo))) = N3.frac (5301425552492) 1099511627776 := root129_rdn_cert (5301425552492 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43185819971102814338243624960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5301425552499 : Int)-1) * 43185819971102814338243624960000 < (208225546430565937927084555533069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35721073622989147659860436844543 rfl
  have hInt84 : (208225546430565937927084555533069 : Int) * 1099511627776 ≤ (5301425552499 : Int) * 43185819971102814338243624960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7464746348113666678383188115456 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F03AtanValue.hi))) = N3.frac (5301425552499) 1099511627776 := root129_rup_cert (5301425552499 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082F03.g.lo = N3.frac (1325356388123) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5301425552492 : Int) * 274877906944 = (1325356388123 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F03AtanValue.lo))) = q11EdgeS002G016082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082F03.g.hi = N3.frac (5301425552499) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5301425552499 : Int) * 1099511627776 = (5301425552499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F03AtanValue.hi))) = q11EdgeS002G016082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082F03.l.lo = N3.frac (1950618638593) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1950618638593 : Int) * 1099511627776 = (1950618638593 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.lo) = q11EdgeS002G016082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082F03.l.hi = N3.frac (975309319297) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (975309319297 : Int) * 549755813888 = (975309319297 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F03LogValue.hi) = q11EdgeS002G016082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082F03.a.lo = N3.frac (26493840109) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (26493840109 : Int) * 17179869184 = (26493840109 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS002G016082F03AtanValue.lo = q11EdgeS002G016082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082F03.a.hi = N3.frac (847802883489) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (847802883489 : Int) * 549755813888 = (847802883489 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G016082F03AtanValue.hi = q11EdgeS002G016082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082F03_exact : edge (q11EdgeS002G016082X + frequencyEdge 3) q11EdgeS002G016082Y = q11EdgeS002G016082F03 := by
  rw [q11EdgeS002G016082F03U_exact]
  exact q11EdgeS002G016082F03AtU_exact

end Li2Lean.P0.Q11Data
end
