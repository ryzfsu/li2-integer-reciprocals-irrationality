/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082F03U : Rat := ((31397785354721214066621 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082F03LogArgument : Rat := ((1000425326904672013529845877867560000226357641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082F03AtanArgument : Rat := ((31397785354721214066621 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082F03U_exact : q11EdgeS004G012082X + frequencyEdge 3 = q11EdgeS004G012082F03U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 2 + (7 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (31397785354721214066621 : Int) * 5556984104937970645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G012082X + frequencyEdge 3) = N3.frac (31397785354721214066621) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082F03U = N3.frac (31397785354721214066621) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31397785354721214066621 : Int) * 5556984104937970645000 = (31397785354721214066621 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X + frequencyEdge 3) = q11EdgeS004G012082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082F03LogArgument_exact : q11EdgeS004G012082F03U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082F03LogArgument := by
  have hBridge1 : q11EdgeS004G012082F03U = N3.frac (31397785354721214066621) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31397785354721214066621 : Int) * (31397785354721214066621 : Int) * (30880072342533258745447043090881716025000000 : Int) = (985820925181145954232623377867560000226357641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082F03U * q11EdgeS004G012082F03U) = N3.frac (985820925181145954232623377867560000226357641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03U ^ 2) = (q11EdgeS004G012082F03U * q11EdgeS004G012082F03U) := pow_two q11EdgeS004G012082F03U
  have hBridge8 : (q11EdgeS004G012082F03U ^ 2) = N3.frac (985820925181145954232623377867560000226357641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((985820925181145954232623377867560000226357641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (1000425326904672013529845877867560000226357641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082F03U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (1000425326904672013529845877867560000226357641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082F03LogArgument = N3.frac (1000425326904672013529845877867560000226357641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1000425326904672013529845877867560000226357641 : Int) * 30880072342533258745447043090881716025000000 = (1000425326904672013529845877867560000226357641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082F03U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082F03AtanArgument_exact : q11EdgeS004G012082F03U / q11EdgeS004G012082Y = q11EdgeS004G012082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G012082F03U = N3.frac (31397785354721214066621) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31397785354721214066621 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (31397785354721214066621 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082F03U / q11EdgeS004G012082Y) = N3.frac (31397785354721214066621) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082F03AtanArgument = N3.frac (31397785354721214066621) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31397785354721214066621 : Int) * 3821570583350000000000 = (31397785354721214066621 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082F03U / q11EdgeS004G012082Y) = q11EdgeS004G012082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082F03LogK : Int := 5
def q11EdgeS004G012082F03LogDown : Rat := ((69572279713 : Rat) / 68719476736)
def q11EdgeS004G012082F03LogUp : Rat := ((1113156475409 : Rat) / 1099511627776)
def q11EdgeS004G012082F03LogY : Rat := ((852802977 : Rat) / 138291756449)
theorem q11EdgeS004G012082F03LogK_exact : logRed q11EdgeS004G012082F03LogArgument = q11EdgeS004G012082F03LogK := by
  have hBridge1 : q11EdgeS004G012082F03LogArgument = N3.frac (1000425326904672013529845877867560000226357641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13648404598487366456190854406147841820972039 : Int) * 1000425326904672013529845877867560000226357641 + (442168965173117983874829989080472034596045883 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082F03LogArgument.num = (1000425326904672013529845877867560000226357641 : Int) ∧ q11EdgeS004G012082F03LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (-13648404598487366456190854406147841820972039) (442168965173117983874829989080472034596045883) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1000425326904672013529845877867560000226357641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1000425326904672013529845877867560000226357641 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1000425326904672013529845877867560000226357641 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (988162314961064279854305378908214912800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1000425326904672013529845877867560000226357641 : Int) * 1 * (988162314961064279854305378908214912800000000 : Int) = (1000425326904672013529845877867560000226357641 : Int) * 30880072342533258745447043090881716025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082F03LogArgument / pow2z (5 : Int)) = N3.frac (1000425326904672013529845877867560000226357641) (988162314961064279854305378908214912800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (988162314961064279854305378908214912800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988162314961064279854305378908214912799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1000425326904672013529845877867560000226357641 : Int) * 3 ≤ (4 : Int) * 988162314961064279854305378908214912800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951373279130241078827683882030179650520927077 rfl
  have hBridge42 : (q11EdgeS004G012082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (988162314961064279854305378908214912800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988162314961064279854305378908214912799999999 rfl
  have hInt45 : (2 : Int) * 988162314961064279854305378908214912800000000 ≤ (1000425326904672013529845877867560000226357641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1024951350791887480880926875786250175079072923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G012082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1000425326904672013529845877867560000226357641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G012082F03LogDown_exact : rdn (q11EdgeS004G012082F03LogArgument / pow2z q11EdgeS004G012082F03LogK) = q11EdgeS004G012082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F03LogArgument = N3.frac (1000425326904672013529845877867560000226357641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (988162314961064279854305378908214912800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1000425326904672013529845877867560000226357641 : Int) * 1 * (988162314961064279854305378908214912800000000 : Int) = (1000425326904672013529845877867560000226357641 : Int) * 30880072342533258745447043090881716025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F03LogArgument / pow2z q11EdgeS004G012082F03LogK) = N3.frac (1000425326904672013529845877867560000226357641) (988162314961064279854305378908214912800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (988162314961064279854305378908214912800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1113156475408 : Int) * 988162314961064279854305378908214912800000000 ≤ (1000425326904672013529845877867560000226357641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224552660446021393000132124797353893045436416 rfl
  have hInt18 : (1000425326904672013529845877867560000226357641 : Int) * 1099511627776 < ((1113156475408 : Int)+1) * 988162314961064279854305378908214912800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763609654515042886854173254110861019754563583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082F03LogArgument / pow2z q11EdgeS004G012082F03LogK)) = N3.frac (1113156475408) 1099511627776 := root129_rdn_cert (1113156475408 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F03LogDown = N3.frac (69572279713) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1113156475408 : Int) * 68719476736 = (69572279713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082F03LogArgument / pow2z q11EdgeS004G012082F03LogK)) = q11EdgeS004G012082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F03LogUp_exact : rup (q11EdgeS004G012082F03LogArgument / pow2z q11EdgeS004G012082F03LogK) = q11EdgeS004G012082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F03LogArgument = N3.frac (1000425326904672013529845877867560000226357641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (988162314961064279854305378908214912800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1000425326904672013529845877867560000226357641 : Int) * 1 * (988162314961064279854305378908214912800000000 : Int) = (1000425326904672013529845877867560000226357641 : Int) * 30880072342533258745447043090881716025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F03LogArgument / pow2z q11EdgeS004G012082F03LogK) = N3.frac (1000425326904672013529845877867560000226357641) (988162314961064279854305378908214912800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (988162314961064279854305378908214912800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1113156475409 : Int)-1) * 988162314961064279854305378908214912800000000 < (1000425326904672013529845877867560000226357641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224552660446021393000132124797353893045436415 rfl
  have hInt18 : (1000425326904672013529845877867560000226357641 : Int) * 1099511627776 ≤ (1113156475409 : Int) * 988162314961064279854305378908214912800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 763609654515042886854173254110861019754563584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082F03LogArgument / pow2z q11EdgeS004G012082F03LogK)) = N3.frac (1113156475409) 1099511627776 := root129_rup_cert (1113156475409 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F03LogUp = N3.frac (1113156475409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1113156475409 : Int) * 1099511627776 = (1113156475409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082F03LogArgument / pow2z q11EdgeS004G012082F03LogK)) = q11EdgeS004G012082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F03LogY_exact : logCoordinate q11EdgeS004G012082F03LogDown = q11EdgeS004G012082F03LogY := by
  have hBridge1 : q11EdgeS004G012082F03LogDown = N3.frac (69572279713) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((69572279713 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (852802977 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082F03LogDown - (1 : Rat)) = N3.frac (852802977) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((69572279713 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (138291756449 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082F03LogDown + (1 : Rat)) = N3.frac (138291756449) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (852802977 : Int) * 68719476736 * (138291756449 : Int) = (852802977 : Int) * 68719476736 * (138291756449 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082F03LogDown - (1 : Rat)) / (q11EdgeS004G012082F03LogDown + (1 : Rat))) = N3.frac (852802977) (138291756449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082F03LogDown = ((q11EdgeS004G012082F03LogDown - (1 : Rat)) / (q11EdgeS004G012082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082F03LogDown = N3.frac (852802977) (138291756449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt23 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (852802977 : Int) * 138291756449 = (852802977 : Int) * 138291756449 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082F03LogDown = q11EdgeS004G012082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082F03LogH0 : Rat := ((140711995249347567384057255562977571449181353491626255204797990536409886381102569113023045739074554203566450434196 : Rat) / 140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055)
def q11EdgeS004G012082F03LogH1 : Rat := ((7357714637699352476974225589009746614279764563909303127057289705708499147390788847831825687 : Rat) / 22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165)
def q11EdgeS004G012082F03LogH2 : Rat := ((76945324932301874045026285244293844382133973084850150273201927141536 : Rat) / 384716174329569243477548194787127325218349362242114454360714086184055)
def q11EdgeS004G012082F03LogH3 : Rat := ((574768106305914402690328447352029430525962705 : Rat) / 4023257742835059142640408702645497027637731211)
def q11EdgeS004G012082F03LogH4 : Rat := ((210377254375503084548372 : Rat) / 1893336380273203775870499)
def q11EdgeS004G012082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F03LogP1 : Rat := ((727272917580062529 : Rat) / 19124609901749533089601)
def q11EdgeS004G012082F03LogP2 : Rat := ((528925896645416424352926723549875841 : Rat) / 365750703894096285694582609331408820694339201)
def q11EdgeS004G012082F03LogP3 : Rat := ((384673480036962610880595723091666661685923034966461889 : Rat) / 6994839533264895335955421723402315003969988404402080988376619748801)
def q11EdgeS004G012082F03LogP4 : Rat := ((279762604142157737504538335776441943599109246080075654544361526515457281 : Rat) / 133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401)
def q11EdgeS004G012082F03LogP5 : Rat := ((203463765344263144107371788932259048230407752424102108289654133977802152102615385008323649 : Rat) / 2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001)
def q11EdgeS004G012082F03LogP6 : Rat := ((147973686243747472316015477152685880837472727404553856973997192427873625899015520594367357230551034889448321 : Rat) / 48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601)
theorem q11EdgeS004G012082F03LogH6_exact : hsum (q11EdgeS004G012082F03LogY ^ 2) 6 0 = q11EdgeS004G012082F03LogH6 := by
  have hBridge1 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt2 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge6 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge8 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082F03LogH5_exact : hsum (q11EdgeS004G012082F03LogY ^ 2) 5 1 = q11EdgeS004G012082F03LogH5 := by
  have hBridge1 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt2 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge6 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge8 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (727272917580062529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19124609901749533089601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH6)) = q11EdgeS004G012082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 5 0 q11EdgeS004G012082F03LogH6 q11EdgeS004G012082F03LogH5 q11EdgeS004G012082F03LogH6_exact hBridge32
theorem q11EdgeS004G012082F03LogH4_exact : hsum (q11EdgeS004G012082F03LogY ^ 2) 4 2 = q11EdgeS004G012082F03LogH4 := by
  have hBridge1 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt2 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge6 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge8 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F03LogH4 = N3.frac (210377254375503084548372) (1893336380273203775870499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210370708919244863985611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (727272917580062529 : Int) * (1 : Int) * (210370708919244863985611 : Int) = (727272917580062529 : Int) * 19124609901749533089601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH5) = N3.frac (727272917580062529) (210370708919244863985611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210370708919244863985611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1893336380273203775870499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210370708919244863985611 + (727272917580062529 : Int) * 9) * (1893336380273203775870499 : Int) = (210377254375503084548372 : Int) * 9 * 210370708919244863985611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH5)) = N3.frac (210377254375503084548372) (1893336380273203775870499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1893336380273203775870499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1893336380273203775870499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210377254375503084548372 : Int) * 1893336380273203775870499 = (210377254375503084548372 : Int) * 1893336380273203775870499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH5)) = q11EdgeS004G012082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 4 1 q11EdgeS004G012082F03LogH5 q11EdgeS004G012082F03LogH4 q11EdgeS004G012082F03LogH5_exact hBridge32
theorem q11EdgeS004G012082F03LogH3_exact : hsum (q11EdgeS004G012082F03LogY ^ 2) 3 3 = q11EdgeS004G012082F03LogH3 := by
  have hBridge1 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt2 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge6 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge8 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F03LogH3 = N3.frac (574768106305914402690328447352029430525962705) (4023257742835059142640408702645497027637731211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F03LogH4 = N3.frac (210377254375503084548372) (1893336380273203775870499) := rfl
  have hInt19 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1893336380273203775870499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4023257742835059142640408702645497027637731211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (727272917580062529 : Int) * (210377254375503084548372 : Int) * (4023257742835059142640408702645497027637731211 : Int) = (17000186620239455984346974101283720572532 : Int) * 19124609901749533089601 * 1893336380273203775870499 := rfl
  have hBridge23 : ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH4) = N3.frac (17000186620239455984346974101283720572532) (4023257742835059142640408702645497027637731211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4023257742835059142640408702645497027637731211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4023257742835059142640408702645497027637731211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4023257742835059142640408702645497027637731211 + (17000186620239455984346974101283720572532 : Int) * 7) * (4023257742835059142640408702645497027637731211 : Int) = (574768106305914402690328447352029430525962705 : Int) * 7 * 4023257742835059142640408702645497027637731211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH4)) = N3.frac (574768106305914402690328447352029430525962705) (4023257742835059142640408702645497027637731211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4023257742835059142640408702645497027637731211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4023257742835059142640408702645497027637731211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (574768106305914402690328447352029430525962705 : Int) * 4023257742835059142640408702645497027637731211 = (574768106305914402690328447352029430525962705 : Int) * 4023257742835059142640408702645497027637731211 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH4)) = q11EdgeS004G012082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 3 2 q11EdgeS004G012082F03LogH4 q11EdgeS004G012082F03LogH3 q11EdgeS004G012082F03LogH4_exact hBridge32
theorem q11EdgeS004G012082F03LogH2_exact : hsum (q11EdgeS004G012082F03LogY ^ 2) 2 4 = q11EdgeS004G012082F03LogH2 := by
  have hBridge1 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt2 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge6 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge8 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F03LogH2 = N3.frac (76945324932301874045026285244293844382133973084850150273201927141536) (384716174329569243477548194787127325218349362242114454360714086184055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F03LogH3 = N3.frac (574768106305914402690328447352029430525962705) (4023257742835059142640408702645497027637731211) := rfl
  have hInt19 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4023257742835059142640408702645497027637731211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76943234865913848695509638957425465043669872448422890872142817236811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (727272917580062529 : Int) * (574768106305914402690328447352029430525962705 : Int) * (76943234865913848695509638957425465043669872448422890872142817236811 : Int) = (418013277605069903329257373675867692820127285451880211821980945 : Int) * 19124609901749533089601 * 4023257742835059142640408702645497027637731211 := rfl
  have hBridge23 : ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH3) = N3.frac (418013277605069903329257373675867692820127285451880211821980945) (76943234865913848695509638957425465043669872448422890872142817236811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76943234865913848695509638957425465043669872448422890872142817236811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384716174329569243477548194787127325218349362242114454360714086184055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76943234865913848695509638957425465043669872448422890872142817236811 + (418013277605069903329257373675867692820127285451880211821980945 : Int) * 5) * (384716174329569243477548194787127325218349362242114454360714086184055 : Int) = (76945324932301874045026285244293844382133973084850150273201927141536 : Int) * 5 * 76943234865913848695509638957425465043669872448422890872142817236811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH3)) = N3.frac (76945324932301874045026285244293844382133973084850150273201927141536) (384716174329569243477548194787127325218349362242114454360714086184055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384716174329569243477548194787127325218349362242114454360714086184055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384716174329569243477548194787127325218349362242114454360714086184055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76945324932301874045026285244293844382133973084850150273201927141536 : Int) * 384716174329569243477548194787127325218349362242114454360714086184055 = (76945324932301874045026285244293844382133973084850150273201927141536 : Int) * 384716174329569243477548194787127325218349362242114454360714086184055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH3)) = q11EdgeS004G012082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 2 3 q11EdgeS004G012082F03LogH3 q11EdgeS004G012082F03LogH2 q11EdgeS004G012082F03LogH3_exact hBridge32
theorem q11EdgeS004G012082F03LogH1_exact : hsum (q11EdgeS004G012082F03LogY ^ 2) 1 5 = q11EdgeS004G012082F03LogH1 := by
  have hBridge1 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt2 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge6 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge8 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F03LogH1 = N3.frac (7357714637699352476974225589009746614279764563909303127057289705708499147390788847831825687) (22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F03LogH2 = N3.frac (76945324932301874045026285244293844382133973084850150273201927141536) (384716174329569243477548194787127325218349362242114454360714086184055) := rfl
  have hInt19 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384716174329569243477548194787127325218349362242114454360714086184055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7357546756946479493640516837105762747133666906586858172460865217641791897662691132492512055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (727272917580062529 : Int) * (76945324932301874045026285244293844382133973084850150273201927141536 : Int) * (7357546756946479493640516837105762747133666906586858172460865217641791897662691132492512055 : Int) = (55960250957661111236250634661289048699219107481651532141496022235749909365905113104544 : Int) * 19124609901749533089601 * 384716174329569243477548194787127325218349362242114454360714086184055 := rfl
  have hBridge23 : ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH2) = N3.frac (55960250957661111236250634661289048699219107481651532141496022235749909365905113104544) (7357546756946479493640516837105762747133666906586858172460865217641791897662691132492512055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7357546756946479493640516837105762747133666906586858172460865217641791897662691132492512055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7357546756946479493640516837105762747133666906586858172460865217641791897662691132492512055 + (55960250957661111236250634661289048699219107481651532141496022235749909365905113104544 : Int) * 3) * (22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165 : Int) = (7357714637699352476974225589009746614279764563909303127057289705708499147390788847831825687 : Int) * 3 * 7357546756946479493640516837105762747133666906586858172460865217641791897662691132492512055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH2)) = N3.frac (7357714637699352476974225589009746614279764563909303127057289705708499147390788847831825687) (22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7357714637699352476974225589009746614279764563909303127057289705708499147390788847831825687 : Int) * 22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165 = (7357714637699352476974225589009746614279764563909303127057289705708499147390788847831825687 : Int) * 22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH2)) = q11EdgeS004G012082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 1 4 q11EdgeS004G012082F03LogH2 q11EdgeS004G012082F03LogH1 q11EdgeS004G012082F03LogH2_exact hBridge32
theorem q11EdgeS004G012082F03LogH0_exact : hsum (q11EdgeS004G012082F03LogY ^ 2) 0 6 = q11EdgeS004G012082F03LogH0 := by
  have hBridge1 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt2 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge6 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge8 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F03LogH0 = N3.frac (140711995249347567384057255562977571449181353491626255204797990536409886381102569113023045739074554203566450434196) (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F03LogH1 = N3.frac (7357714637699352476974225589009746614279764563909303127057289705708499147390788847831825687) (22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165) := rfl
  have hInt19 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (727272917580062529 : Int) * (7357714637699352476974225589009746614279764563909303127057289705708499147390788847831825687 : Int) * (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 : Int) = (1783688863760380268448141839130415041525208818398619851705996402964383840397949898841188574399447984562794141 : Int) * 19124609901749533089601 * 22072640270839438480921550511317288241401000719760574517382595652925375692988073397477536165 := rfl
  have hBridge23 : ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH1) = N3.frac (1783688863760380268448141839130415041525208818398619851705996402964383840397949898841188574399447984562794141) (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 + (1783688863760380268448141839130415041525208818398619851705996402964383840397949898841188574399447984562794141 : Int) * 1) * (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 : Int) = (140711995249347567384057255562977571449181353491626255204797990536409886381102569113023045739074554203566450434196 : Int) * 1 * 140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH1)) = N3.frac (140711995249347567384057255562977571449181353491626255204797990536409886381102569113023045739074554203566450434196) (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140711995249347567384057255562977571449181353491626255204797990536409886381102569113023045739074554203566450434196 : Int) * 140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 = (140711995249347567384057255562977571449181353491626255204797990536409886381102569113023045739074554203566450434196 : Int) * 140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F03LogY ^ 2) * q11EdgeS004G012082F03LogH1)) = q11EdgeS004G012082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 0 5 q11EdgeS004G012082F03LogH1 q11EdgeS004G012082F03LogH0 q11EdgeS004G012082F03LogH1_exact hBridge32
theorem q11EdgeS004G012082F03LogP0_exact : (q11EdgeS004G012082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F03LogP0 := by
  have hBridge1 : q11EdgeS004G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082F03LogP1_exact : (q11EdgeS004G012082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F03LogP1 := by
  have hBridge1 : q11EdgeS004G012082F03LogP1 = N3.frac (727272917580062529) (19124609901749533089601) := rfl
  have hBridge2 : q11EdgeS004G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt4 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge8 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge10 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (727272917580062529 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 1 * 19124609901749533089601 := rfl
  have hBridge15 : (q11EdgeS004G012082F03LogP0 * (q11EdgeS004G012082F03LogY ^ 2)) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (727272917580062529 : Int) * 19124609901749533089601 = (727272917580062529 : Int) * 19124609901749533089601 := rfl
  have hBridge19 : (q11EdgeS004G012082F03LogP0 * (q11EdgeS004G012082F03LogY ^ 2)) = q11EdgeS004G012082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 0 q11EdgeS004G012082F03LogP0 q11EdgeS004G012082F03LogP1 q11EdgeS004G012082F03LogP0_exact hBridge19
theorem q11EdgeS004G012082F03LogP2_exact : (q11EdgeS004G012082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F03LogP2 := by
  have hBridge1 : q11EdgeS004G012082F03LogP2 = N3.frac (528925896645416424352926723549875841) (365750703894096285694582609331408820694339201) := rfl
  have hBridge2 : q11EdgeS004G012082F03LogP1 = N3.frac (727272917580062529) (19124609901749533089601) := rfl
  have hBridge3 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt4 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge8 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge10 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge9.trans hBridge8
  have hInt11 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (365750703894096285694582609331408820694339201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (727272917580062529 : Int) * (727272917580062529 : Int) * (365750703894096285694582609331408820694339201 : Int) = (528925896645416424352926723549875841 : Int) * 19124609901749533089601 * 19124609901749533089601 := rfl
  have hBridge15 : (q11EdgeS004G012082F03LogP1 * (q11EdgeS004G012082F03LogY ^ 2)) = N3.frac (528925896645416424352926723549875841) (365750703894096285694582609331408820694339201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (365750703894096285694582609331408820694339201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (365750703894096285694582609331408820694339201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (528925896645416424352926723549875841 : Int) * 365750703894096285694582609331408820694339201 = (528925896645416424352926723549875841 : Int) * 365750703894096285694582609331408820694339201 := rfl
  have hBridge19 : (q11EdgeS004G012082F03LogP1 * (q11EdgeS004G012082F03LogY ^ 2)) = q11EdgeS004G012082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 1 q11EdgeS004G012082F03LogP1 q11EdgeS004G012082F03LogP2 q11EdgeS004G012082F03LogP1_exact hBridge19
theorem q11EdgeS004G012082F03LogP3_exact : (q11EdgeS004G012082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F03LogP3 := by
  have hBridge1 : q11EdgeS004G012082F03LogP3 = N3.frac (384673480036962610880595723091666661685923034966461889) (6994839533264895335955421723402315003969988404402080988376619748801) := rfl
  have hBridge2 : q11EdgeS004G012082F03LogP2 = N3.frac (528925896645416424352926723549875841) (365750703894096285694582609331408820694339201) := rfl
  have hBridge3 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt4 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge8 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge10 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge9.trans hBridge8
  have hInt11 : (365750703894096285694582609331408820694339201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6994839533264895335955421723402315003969988404402080988376619748801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (528925896645416424352926723549875841 : Int) * (727272917580062529 : Int) * (6994839533264895335955421723402315003969988404402080988376619748801 : Int) = (384673480036962610880595723091666661685923034966461889 : Int) * 365750703894096285694582609331408820694339201 * 19124609901749533089601 := rfl
  have hBridge15 : (q11EdgeS004G012082F03LogP2 * (q11EdgeS004G012082F03LogY ^ 2)) = N3.frac (384673480036962610880595723091666661685923034966461889) (6994839533264895335955421723402315003969988404402080988376619748801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6994839533264895335955421723402315003969988404402080988376619748801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6994839533264895335955421723402315003969988404402080988376619748801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (384673480036962610880595723091666661685923034966461889 : Int) * 6994839533264895335955421723402315003969988404402080988376619748801 = (384673480036962610880595723091666661685923034966461889 : Int) * 6994839533264895335955421723402315003969988404402080988376619748801 := rfl
  have hBridge19 : (q11EdgeS004G012082F03LogP2 * (q11EdgeS004G012082F03LogY ^ 2)) = q11EdgeS004G012082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 2 q11EdgeS004G012082F03LogP2 q11EdgeS004G012082F03LogP3 q11EdgeS004G012082F03LogP2_exact hBridge19
theorem q11EdgeS004G012082F03LogP4_exact : (q11EdgeS004G012082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F03LogP4 := by
  have hBridge1 : q11EdgeS004G012082F03LogP4 = N3.frac (279762604142157737504538335776441943599109246080075654544361526515457281) (133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401) := rfl
  have hBridge2 : q11EdgeS004G012082F03LogP3 = N3.frac (384673480036962610880595723091666661685923034966461889) (6994839533264895335955421723402315003969988404402080988376619748801) := rfl
  have hBridge3 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt4 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge8 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge10 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge9.trans hBridge8
  have hInt11 : (6994839533264895335955421723402315003969988404402080988376619748801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384673480036962610880595723091666661685923034966461889 : Int) * (727272917580062529 : Int) * (133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401 : Int) = (279762604142157737504538335776441943599109246080075654544361526515457281 : Int) * 6994839533264895335955421723402315003969988404402080988376619748801 * 19124609901749533089601 := rfl
  have hBridge15 : (q11EdgeS004G012082F03LogP3 * (q11EdgeS004G012082F03LogY ^ 2)) = N3.frac (279762604142157737504538335776441943599109246080075654544361526515457281) (133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (279762604142157737504538335776441943599109246080075654544361526515457281 : Int) * 133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401 = (279762604142157737504538335776441943599109246080075654544361526515457281 : Int) * 133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401 := rfl
  have hBridge19 : (q11EdgeS004G012082F03LogP3 * (q11EdgeS004G012082F03LogY ^ 2)) = q11EdgeS004G012082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 3 q11EdgeS004G012082F03LogP3 q11EdgeS004G012082F03LogP4 q11EdgeS004G012082F03LogP3_exact hBridge19
theorem q11EdgeS004G012082F03LogP5_exact : (q11EdgeS004G012082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F03LogP5 := by
  have hBridge1 : q11EdgeS004G012082F03LogP5 = N3.frac (203463765344263144107371788932259048230407752424102108289654133977802152102615385008323649) (2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001) := rfl
  have hBridge2 : q11EdgeS004G012082F03LogP4 = N3.frac (279762604142157737504538335776441943599109246080075654544361526515457281) (133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401) := rfl
  have hBridge3 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt4 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge8 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge10 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge9.trans hBridge8
  have hInt11 : (133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (279762604142157737504538335776441943599109246080075654544361526515457281 : Int) * (727272917580062529 : Int) * (2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001 : Int) = (203463765344263144107371788932259048230407752424102108289654133977802152102615385008323649 : Int) * 133773577399026899884373033401922959038793943756124694044743003957123489048412566045318401 * 19124609901749533089601 := rfl
  have hBridge15 : (q11EdgeS004G012082F03LogP4 * (q11EdgeS004G012082F03LogY ^ 2)) = N3.frac (203463765344263144107371788932259048230407752424102108289654133977802152102615385008323649) (2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203463765344263144107371788932259048230407752424102108289654133977802152102615385008323649 : Int) * 2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001 = (203463765344263144107371788932259048230407752424102108289654133977802152102615385008323649 : Int) * 2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001 := rfl
  have hBridge19 : (q11EdgeS004G012082F03LogP4 * (q11EdgeS004G012082F03LogY ^ 2)) = q11EdgeS004G012082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 4 q11EdgeS004G012082F03LogP4 q11EdgeS004G012082F03LogP5 q11EdgeS004G012082F03LogP4_exact hBridge19
theorem q11EdgeS004G012082F03LogP6_exact : (q11EdgeS004G012082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F03LogP6 := by
  have hBridge1 : q11EdgeS004G012082F03LogP6 = N3.frac (147973686243747472316015477152685880837472727404553856973997192427873625899015520594367357230551034889448321) (48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601) := rfl
  have hBridge2 : q11EdgeS004G012082F03LogP5 = N3.frac (203463765344263144107371788932259048230407752424102108289654133977802152102615385008323649) (2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001) := rfl
  have hBridge3 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hInt4 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge8 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge10 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge9.trans hBridge8
  have hInt11 : (2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203463765344263144107371788932259048230407752424102108289654133977802152102615385008323649 : Int) * (727272917580062529 : Int) * (48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601 : Int) = (147973686243747472316015477152685880837472727404553856973997192427873625899015520594367357230551034889448321 : Int) * 2558367482917887400068887407657062564257087786960142846999023355272853127222948566602258264554548268283307048001 * 19124609901749533089601 := rfl
  have hBridge15 : (q11EdgeS004G012082F03LogP5 * (q11EdgeS004G012082F03LogY ^ 2)) = N3.frac (147973686243747472316015477152685880837472727404553856973997192427873625899015520594367357230551034889448321) (48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147973686243747472316015477152685880837472727404553856973997192427873625899015520594367357230551034889448321 : Int) * 48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601 = (147973686243747472316015477152685880837472727404553856973997192427873625899015520594367357230551034889448321 : Int) * 48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601 := rfl
  have hBridge19 : (q11EdgeS004G012082F03LogP5 * (q11EdgeS004G012082F03LogY ^ 2)) = q11EdgeS004G012082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03LogY ^ 2) 5 q11EdgeS004G012082F03LogP5 q11EdgeS004G012082F03LogP6 q11EdgeS004G012082F03LogP5_exact hBridge19
def q11EdgeS004G012082F03LogPositive : QI := ⟨((3824177799857 : Rat) / 1099511627776), ((3824177799859 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082F03LogPositive_exact : logPos q11EdgeS004G012082F03LogArgument q11EdgeS004G012082F03LogK = q11EdgeS004G012082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082F03LogArgument q11EdgeS004G012082F03LogK q11EdgeS004G012082F03LogDown q11EdgeS004G012082F03LogUp q11EdgeS004G012082F03LogY q11EdgeS004G012082F03LogH0 q11EdgeS004G012082F03LogP6 q11EdgeS004G012082F03LogPositive
    q11EdgeS004G012082F03LogDown_exact q11EdgeS004G012082F03LogUp_exact q11EdgeS004G012082F03LogY_exact q11EdgeS004G012082F03LogH0_exact q11EdgeS004G012082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F03LogDown = N3.frac (69572279713) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G012082F03LogUp = N3.frac (1113156475409) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082F03LogY = N3.frac (852802977) (138291756449) := rfl
  have hBridge7 : q11EdgeS004G012082F03LogH0 = N3.frac (140711995249347567384057255562977571449181353491626255204797990536409886381102569113023045739074554203566450434196) (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055) := rfl
  have hBridge8 : q11EdgeS004G012082F03LogP6 = N3.frac (147973686243747472316015477152685880837472727404553856973997192427873625899015520594367357230551034889448321) (48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (69572279713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69572279712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (138291756449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138291756448 rfl
  have hInt15 : (0 : Int) * 138291756449 ≤ (852802977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 852802977 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G012082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (852802977 : Int) * (140711995249347567384057255562977571449181353491626255204797990536409886381102569113023045739074554203566450434196 : Int) * (19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 : Int) = (119999608448253462772832129882557083916092062470548215010013471013068177998036027481934302875889945049749332947605291401492 : Int) * 138291756449 * 140710211560483807003788807421138441034139828282807856584946284540006921997262171163124204550500154755581887640055 := rfl
  have hBridge21 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0) = N3.frac (119999608448253462772832129882557083916092062470548215010013471013068177998036027481934302875889945049749332947605291401492) (19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (119999608448253462772832129882557083916092062470548215010013471013068177998036027481934302875889945049749332947605291401492 : Int) * (19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 : Int) = (239999216896506925545664259765114167832184124941096430020026942026136355996072054963868605751779890099498665895210582802984 : Int) * 1 * 19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) = N3.frac (239999216896506925545664259765114167832184124941096430020026942026136355996072054963868605751779890099498665895210582802984) (19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6766308648643611760398340619257152006513303092663914395000919000603306230862885303216168338945593481396067591769273227836057074627782353798338849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (852802977 : Int) * (147973686243747472316015477152685880837472727404553856973997192427873625899015520594367357230551034889448321 : Int) * (6766308648643611760398340619257152006513303092663914395000919000603306230862885303216168338945593481396067591769273227836057074627782353798338849 : Int) = (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617 : Int) * 138291756449 * 48927780096125458825166769932093944247863351488379897184314769745536925679914033870065017695533496126128645232746278225962928340937601 := rfl
  have hBridge31 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) = N3.frac (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617) (6766308648643611760398340619257152006513303092663914395000919000603306230862885303216168338945593481396067591769273227836057074627782353798338849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (138291756449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (852802977 : Int) * (852802977 : Int) * (19124609901749533089601 : Int) = (727272917580062529 : Int) * 138291756449 * 138291756449 := rfl
  have hBridge36 : (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) = N3.frac (727272917580062529) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G012082F03LogY ^ 2) = (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogY) := pow_two q11EdgeS004G012082F03LogY
  have hBridge38 : (q11EdgeS004G012082F03LogY ^ 2) = N3.frac (727272917580062529) (19124609901749533089601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19124609901749533089601 - (727272917580062529 : Int) * 1) * (19124609901749533089601 : Int) = (19123882628831953027072 : Int) * 1 * 19124609901749533089601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2)) = N3.frac (19123882628831953027072) (19124609901749533089601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6766308648643611760398340619257152006513303092663914395000919000603306230862885303216168338945593481396067591769273227836057074627782353798338849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19124609901749533089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6766051338661477375665238249211576554353296009505774652962099144479110380805292893677050887285462612570025650493974215926698689616823707215331328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19123882628831953027072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617 : Int) * 19124609901749533089601 * (6766051338661477375665238249211576554353296009505774652962099144479110380805292893677050887285462612570025650493974215926698689616823707215331328 : Int) = (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617 : Int) * 6766308648643611760398340619257152006513303092663914395000919000603306230862885303216168338945593481396067591769273227836057074627782353798338849 * (19123882628831953027072 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))) = N3.frac (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617) (6766051338661477375665238249211576554353296009505774652962099144479110380805292893677050887285462612570025650493974215926698689616823707215331328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6766051338661477375665238249211576554353296009505774652962099144479110380805292893677050887285462612570025650493974215926698689616823707215331328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3383025669330738687832619124605788277176648004752887326481049572239555190402646446838525443642731306285012825246987107963349344808411853607665664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617 : Int) * (3383025669330738687832619124605788277176648004752887326481049572239555190402646446838525443642731306285012825246987107963349344808411853607665664 : Int) = (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617 : Int) * 1 * 6766051338661477375665238249211576554353296009505774652962099144479110380805292893677050887285462612570025650493974215926698689616823707215331328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2)))) = N3.frac (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617) (3383025669330738687832619124605788277176648004752887326481049572239555190402646446838525443642731306285012825246987107963349344808411853607665664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G012082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G012082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G012082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G012082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1113156475409 : Int) * 68719476736 - (69572279713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS004G012082F03LogUp - q11EdgeS004G012082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1113156475408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69572279713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1113156475408 : Int) = (1 : Int) * 1099511627776 * (69572279713 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G012082F03LogUp - q11EdgeS004G012082F03LogDown) / q11EdgeS004G012082F03LogDown) = N3.frac (1) (1113156475408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3383025669330738687832619124605788277176648004752887326481049572239555190402646446838525443642731306285012825246987107963349344808411853607665664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((239999216896506925545664259765114167832184124941096430020026942026136355996072054963868605751779890099498665895210582802984 : Int) * 3383025669330738687832619124605788277176648004752887326481049572239555190402646446838525443642731306285012825246987107963349344808411853607665664 - (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617 : Int) * 19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695) * (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 : Int) = (2294858427470190471158188285106054842411337075442268082927679628854183374416857109101539829472744458192646025756892523333441753907510250692352489 : Int) * 19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 * 3383025669330738687832619124605788277176648004752887326481049572239555190402646446838525443642731306285012825246987107963349344808411853607665664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))))) = N3.frac (2294858427470190471158188285106054842411337075442268082927679628854183374416857109101539829472744458192646025756892523333441753907510250692352489) (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G012082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2294858427470190471158188285106054842411337075442268082927679628854183374416857109101539829472744458192646025756892523333441753907510250692352489 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520) * (3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 : Int) = (12343442957946092902414705463661295836868725975979447570169800448956023288792959068899003998941130979543079406671606029308373084413578921327685152181895331128709 : Int) * 186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))))) + ((q11EdgeS004G012082F03LogK : Rat) * L2.lo)) = N3.frac (12343442957946092902414705463661295836868725975979447570169800448956023288792959068899003998941130979543079406671606029308373084413578921327685152181895331128709) (3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3383025669330738687832619124605788277176648004752887326481049572239555190402646446838525443642731306285012825246987107963349344808411853607665664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((239999216896506925545664259765114167832184124941096430020026942026136355996072054963868605751779890099498665895210582802984 : Int) * 3383025669330738687832619124605788277176648004752887326481049572239555190402646446838525443642731306285012825246987107963349344808411853607665664 + (126192400146331792027323083693886002724063995086913012584257017292132485946464737332081291677836397904152394036451617 : Int) * 19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695) * (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 : Int) = (2294858427470190471158188298987218858507834198447807289255139928501222833977288493369811731607317912303767132285834607895445523364273594702030359 : Int) * 19459062307009690870776282176116241061804812827096745996709112461354091253619520819291723545634624922595739528794169436964695 * 3383025669330738687832619124605788277176648004752887326481049572239555190402646446838525443642731306285012825246987107963349344808411853607665664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))))) = N3.frac (2294858427470190471158188298987218858507834198447807289255139928501222833977288493369811731607317912303767132285834607895445523364273594702030359) (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1113156475408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2294858427470190471158188298987218858507834198447807289255139928501222833977288493369811731607317912303767132285834607895445523364273594702030359 : Int) * 1113156475408 + (1 : Int) * 186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520) * (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 : Int) = (2294858427637342543597054166677326646665608133757615260910703581868991957270692264990002698699416069327714887501385073305656339458765791765259799 : Int) * 186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 * 1113156475408 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))))) + ((q11EdgeS004G012082F03LogUp - q11EdgeS004G012082F03LogDown) / q11EdgeS004G012082F03LogDown)) = N3.frac (2294858427637342543597054166677326646665608133757615260910703581868991957270692264990002698699416069327714887501385073305656339458765791765259799) (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G012082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2294858427637342543597054166677326646665608133757615260910703581868991957270692264990002698699416069327714887501385073305656339458765791765259799 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520) * (3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 : Int) = (12343442957949281075200830607487536852177263293590797418997288435603092315694893192667893245816653581319501208405505024883335569011627646375041345339516967705211 : Int) * 186066411813190627830794051853318355244715640261408802956457726473175535472145554576118899400350221845675705388584290937984213964462651948421611520 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))))) + ((q11EdgeS004G012082F03LogUp - q11EdgeS004G012082F03LogDown) / q11EdgeS004G012082F03LogDown)) + ((q11EdgeS004G012082F03LogK : Rat) * L2.hi)) = N3.frac (12343442957949281075200830607487536852177263293590797418997288435603092315694893192667893245816653581319501208405505024883335569011627646375041345339516967705211) (3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3824177799857 : Int) * 3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 ≤ (12343442957946092902414705463661295836868725975979447570169800448956023288792959068899003998941130979543079406671606029308373084413578921327685152181895331128709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2786853645132932598799162386468495965805191535489422998438207193432685844184300190932085708592741811976812179526173057603404511199276456249213566181355955421184 rfl
  have hInt114 : (12343442957946092902414705463661295836868725975979447570169800448956023288792959068899003998941130979543079406671606029308373084413578921327685152181895331128709 : Int) * 1099511627776 < ((3824177799857 : Int)+1) * 3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762081516709234832665873087418344000868004117689913605803311332132948606196894011035514148744260405233494090855454806051384726098976640301186433818644044578815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))))) + ((q11EdgeS004G012082F03LogK : Rat) * L2.lo))) = N3.frac (3824177799857) 1099511627776 := root129_rdn_cert (3824177799857 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3824177799859 : Int)-1) * 3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 < (12343442957949281075200830607487536852177263293590797418997288435603092315694893192667893245816653581319501208405505024883335569011627646375041345339516967705211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2743351532994367163366502557766456955627980299232927605600506856244974141654773848533063781127904035980529732942967664482498024081093983710052539128169927540735 rfl
  have hInt118 : (12343442957949281075200830607487536852177263293590797418997288435603092315694893192667893245816653581319501208405505024883335569011627646375041345339516967705211 : Int) * 1099511627776 ≤ (3824177799859 : Int) * 3548935161842167431465035473886839966673195653179336604241518525565634450381194201967599857337002217210306270381627863654789237298253096550400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805583628847800268098532916120383011045215353946408998641011669320660308726420353434536076209098181229776537438660199172291213217159112840347460871830072459264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))))) + ((q11EdgeS004G012082F03LogUp - q11EdgeS004G012082F03LogDown) / q11EdgeS004G012082F03LogDown)) + ((q11EdgeS004G012082F03LogK : Rat) * L2.hi))) = N3.frac (3824177799859) 1099511627776 := root129_rup_cert (3824177799859 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G012082F03LogPositive.lo = N3.frac (3824177799857) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G012082F03LogPositive.hi = N3.frac (3824177799859) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3824177799857 : Int) * 1099511627776 = (3824177799857 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))))) + ((q11EdgeS004G012082F03LogK : Rat) * L2.lo))) = q11EdgeS004G012082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3824177799859 : Int) * 1099511627776 = (3824177799859 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082F03LogY * q11EdgeS004G012082F03LogP6) / ((1 : Rat) - (q11EdgeS004G012082F03LogY ^ 2))))) + ((q11EdgeS004G012082F03LogUp - q11EdgeS004G012082F03LogDown) / q11EdgeS004G012082F03LogDown)) + ((q11EdgeS004G012082F03LogK : Rat) * L2.hi))) = q11EdgeS004G012082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G012082F03LogValue : QI := ⟨((3824177799857 : Rat) / 1099511627776), ((3824177799859 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082F03LogValue_exact : logI q11EdgeS004G012082F03LogArgument = q11EdgeS004G012082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082F03LogArgument q11EdgeS004G012082F03LogK q11EdgeS004G012082F03LogPositive q11EdgeS004G012082F03LogValue q11EdgeS004G012082F03LogK_exact q11EdgeS004G012082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F03LogArgument = N3.frac (1000425326904672013529845877867560000226357641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (1000425326904672013529845877867560000226357641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000425326904672013529845877867560000226357640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F03LogPositive.lo = N3.frac (3824177799857) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082F03LogPositive.hi = N3.frac (3824177799859) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G012082F03LogValue.lo = N3.frac (3824177799857) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082F03LogValue.hi = N3.frac (3824177799859) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3824177799857 : Int) * 1099511627776 = (3824177799857 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082F03LogPositive.lo = q11EdgeS004G012082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3824177799859 : Int) * 1099511627776 = (3824177799859 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G012082F03LogPositive.hi = q11EdgeS004G012082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082F03AtanMagnitude : Rat := ((31397785354721214066621 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082F03AtanReduced : Rat := ((3821570583350000000000 : Rat) / 31397785354721214066621)
def q11EdgeS004G012082F03AtanRatio : Rat := ((3821570583350000000000 : Rat) / 31397785354721214066621)
def q11EdgeS004G012082F03AtanDown : Rat := ((16728334679 : Rat) / 137438953472)
def q11EdgeS004G012082F03AtanUp : Rat := ((133826677433 : Rat) / 1099511627776)
def q11EdgeS004G012082F03AtanIndex : Nat := 0
theorem q11EdgeS004G012082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082F03AtanArgument = q11EdgeS004G012082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082F03AtanArgument = N3.frac (31397785354721214066621) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (31397785354721214066621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31397785354721214066621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082F03AtanMagnitude = N3.frac (31397785354721214066621) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31397785354721214066621 : Int) * 3821570583350000000000 = (31397785354721214066621 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082F03AtanArgument = q11EdgeS004G012082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082F03AtanMagnitude = q11EdgeS004G012082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G012082F03AtanMagnitude = N3.frac (31397785354721214066621) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (31397785354721214066621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27576214771371214066620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (31397785354721214066621 : Int) = (3821570583350000000000 : Int) * 1 * (31397785354721214066621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082F03AtanMagnitude) = N3.frac (3821570583350000000000) (31397785354721214066621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082F03AtanReduced = N3.frac (3821570583350000000000) (31397785354721214066621) := rfl
  have hInt14 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 31397785354721214066621 = (3821570583350000000000 : Int) * 31397785354721214066621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082F03AtanMagnitude) = q11EdgeS004G012082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082F03AtanIndex_exact : atIdx q11EdgeS004G012082F03AtanReduced = q11EdgeS004G012082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G012082F03AtanReduced = N3.frac (3821570583350000000000) (31397785354721214066621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31397785354721214066621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31397785354721214066620 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3821570583350000000000 : Int) * 8 < (1 : Int) * 31397785354721214066621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825220687921214066620 rfl
  have hBridge13 : q11EdgeS004G012082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G012082F03AtanIndex]
theorem q11EdgeS004G012082F03AtanRatio_exact : (q11EdgeS004G012082F03AtanReduced - (q11EdgeS004G012082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082F03AtanReduced * ((q11EdgeS004G012082F03AtanIndex : Rat) / 4)) = q11EdgeS004G012082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G012082F03AtanReduced = N3.frac (3821570583350000000000) (31397785354721214066621) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G012082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G012082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G012082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 1 - (0 : Int) * 31397785354721214066621) * (31397785354721214066621 : Int) = (3821570583350000000000 : Int) * 31397785354721214066621 * 1 := rfl
  have hBridge16 : (q11EdgeS004G012082F03AtanReduced - ((q11EdgeS004G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3821570583350000000000) (31397785354721214066621) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31397785354721214066621 * 1 := rfl
  have hBridge22 : (q11EdgeS004G012082F03AtanReduced * ((q11EdgeS004G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082F03AtanReduced * ((q11EdgeS004G012082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3821570583350000000000 : Int) * 1 * (31397785354721214066621 : Int) = (3821570583350000000000 : Int) * 31397785354721214066621 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082F03AtanReduced - ((q11EdgeS004G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F03AtanReduced * ((q11EdgeS004G012082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3821570583350000000000) (31397785354721214066621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082F03AtanRatio = N3.frac (3821570583350000000000) (31397785354721214066621) := rfl
  have hInt35 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31397785354721214066621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3821570583350000000000 : Int) * 31397785354721214066621 = (3821570583350000000000 : Int) * 31397785354721214066621 := rfl
  have hBridge38 : ((q11EdgeS004G012082F03AtanReduced - ((q11EdgeS004G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F03AtanReduced * ((q11EdgeS004G012082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082F03AtanDown_exact : rdn q11EdgeS004G012082F03AtanRatio = q11EdgeS004G012082F03AtanDown := by
  have hBridge1 : q11EdgeS004G012082F03AtanRatio = N3.frac (3821570583350000000000) (31397785354721214066621) := rfl
  have hInt2 : 0 < (31397785354721214066621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (133826677432 : Int) * 31397785354721214066621 ≤ (3821570583350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14586769948490474802728 rfl
  have hInt4 : (3821570583350000000000 : Int) * 1099511627776 < ((133826677432 : Int)+1) * 31397785354721214066621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16811015406230739263892 rfl
  have hBridge5 : (rdn q11EdgeS004G012082F03AtanRatio) = N3.frac (133826677432) 1099511627776 := root129_rdn_cert (133826677432 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133826677432 : Int) * 137438953472 = (16728334679 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082F03AtanRatio) = q11EdgeS004G012082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082F03AtanUp_exact : rup q11EdgeS004G012082F03AtanRatio = q11EdgeS004G012082F03AtanUp := by
  have hBridge1 : q11EdgeS004G012082F03AtanRatio = N3.frac (3821570583350000000000) (31397785354721214066621) := rfl
  have hInt2 : 0 < (31397785354721214066621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((133826677433 : Int)-1) * 31397785354721214066621 < (3821570583350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14586769948490474802727 rfl
  have hInt4 : (3821570583350000000000 : Int) * 1099511627776 ≤ (133826677433 : Int) * 31397785354721214066621 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16811015406230739263893 rfl
  have hBridge5 : (rup q11EdgeS004G012082F03AtanRatio) = N3.frac (133826677433) 1099511627776 := root129_rup_cert (133826677433 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F03AtanUp = N3.frac (133826677433) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133826677433 : Int) * 1099511627776 = (133826677433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082F03AtanRatio) = q11EdgeS004G012082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082F03AtanH0 : Rat := ((1184602448931495062131753844950735776994930961091474602455744287860162113499831793056177711395145742086522069259331 : Rat) / (495 * 2 ^ 370))
def q11EdgeS004G012082F03AtanH1 : Rat := ((20822163092558443666078070559941923727862820403454944733237816956785680331392106084975578989 : Rat) / (495 * 2 ^ 296))
def q11EdgeS004G012082F03AtanH2 : Rat := ((660278282689564139808759770612843513256202859150575562468252990423011 : Rat) / (495 * 2 ^ 222))
def q11EdgeS004G012082F03AtanH3 : Rat := ((34922293784641821721498479455771902800417865759 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G012082F03AtanH4 : Rat := ((205265590616070683105255 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G012082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F03AtanP1 : Rat := ((279837181132634033041 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G012082F03AtanP2 : Rat := ((78308847944258628839300381562721079707681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G012082F03AtanP3 : Rat := ((21913727266465398154956564692457363922187609987076756375487921 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G012082F03AtanP4 : Rat := ((6132275666357018880037480471149130122015328141850198750767077400300273316410397761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G012082F03AtanP5 : Rat := ((1716038736401593156301582843626076404075741437847117136978996923290494506400237582897059085148426421201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G012082F03AtanP6 : Rat := ((480211442709029051231852124936228655249272148479396325522980737473954827613777733731284925118593127496112096719730816902241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G012082F03AtanH6_exact : hsum (-q11EdgeS004G012082F03AtanDown ^ 2) 6 0 = q11EdgeS004G012082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge8 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (-279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082F03AtanH5_exact : hsum (-q11EdgeS004G012082F03AtanDown ^ 2) 5 1 = q11EdgeS004G012082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge8 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (-279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-279837181132634033041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH6)) = q11EdgeS004G012082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F03AtanDown ^ 2) 5 0 q11EdgeS004G012082F03AtanH6 q11EdgeS004G012082F03AtanH5 q11EdgeS004G012082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_def4cd8fd317dea7 : q11EdgeS004G012082F03AtanH4 = N3.frac (205265590616070683105255) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanH4_exact : hsum (-q11EdgeS004G012082F03AtanDown ^ 2) 4 2 = q11EdgeS004G012082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge8 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (-279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F03AtanH4 = N3.frac (205265590616070683105255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_def4cd8fd317dea7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-279837181132634033041 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-279837181132634033041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH5) = N3.frac (-279837181132634033041) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-279837181132634033041 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205265590616070683105255 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH5)) = N3.frac (205265590616070683105255) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205265590616070683105255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205265590616070683105255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH5)) = q11EdgeS004G012082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F03AtanDown ^ 2) 4 1 q11EdgeS004G012082F03AtanH5 q11EdgeS004G012082F03AtanH4 q11EdgeS004G012082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b1a2ffc5d909e88 : q11EdgeS004G012082F03AtanH3 = N3.frac (34922293784641821721498479455771902800417865759) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanH3_exact : hsum (-q11EdgeS004G012082F03AtanDown ^ 2) 3 3 = q11EdgeS004G012082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge8 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (-279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F03AtanH3 = N3.frac (34922293784641821721498479455771902800417865759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5b1a2ffc5d909e88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F03AtanH4 = N3.frac (205265590616070683105255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_def4cd8fd317dea7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-279837181132634033041 : Int) * (205265590616070683105255 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-57440944261526476384871184014728832150730455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH4) = N3.frac (-57440944261526476384871184014728832150730455) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-57440944261526476384871184014728832150730455 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (34922293784641821721498479455771902800417865759 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH4)) = N3.frac (34922293784641821721498479455771902800417865759) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (34922293784641821721498479455771902800417865759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (34922293784641821721498479455771902800417865759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH4)) = q11EdgeS004G012082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F03AtanDown ^ 2) 3 2 q11EdgeS004G012082F03AtanH4 q11EdgeS004G012082F03AtanH3 q11EdgeS004G012082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_07d66b458d5e6878 : q11EdgeS004G012082F03AtanH2 = N3.frac (660278282689564139808759770612843513256202859150575562468252990423011) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanH2_exact : hsum (-q11EdgeS004G012082F03AtanDown ^ 2) 2 4 = q11EdgeS004G012082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge8 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (-279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F03AtanH2 = N3.frac (660278282689564139808759770612843513256202859150575562468252990423011) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_07d66b458d5e6878
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F03AtanH3 = N3.frac (34922293784641821721498479455771902800417865759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5b1a2ffc5d909e88
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-279837181132634033041 : Int) * (34922293784641821721498479455771902800417865759 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-1396079464482839021849770558178469183263293061460721287812272649017 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH3) = N3.frac (-1396079464482839021849770558178469183263293061460721287812272649017) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-1396079464482839021849770558178469183263293061460721287812272649017 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (660278282689564139808759770612843513256202859150575562468252990423011 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH3)) = N3.frac (660278282689564139808759770612843513256202859150575562468252990423011) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (660278282689564139808759770612843513256202859150575562468252990423011 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (660278282689564139808759770612843513256202859150575562468252990423011 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH3)) = q11EdgeS004G012082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F03AtanDown ^ 2) 2 3 q11EdgeS004G012082F03AtanH3 q11EdgeS004G012082F03AtanH2 q11EdgeS004G012082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2c58af005e2b4c25 : q11EdgeS004G012082F03AtanH1 = N3.frac (20822163092558443666078070559941923727862820403454944733237816956785680331392106084975578989) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanH1_exact : hsum (-q11EdgeS004G012082F03AtanDown ^ 2) 1 5 = q11EdgeS004G012082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge8 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (-279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F03AtanH1 = N3.frac (20822163092558443666078070559941923727862820403454944733237816956785680331392106084975578989) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2c58af005e2b4c25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F03AtanH2 = N3.frac (660278282689564139808759770612843513256202859150575562468252990423011) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_07d66b458d5e6878
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-279837181132634033041 : Int) * (660278282689564139808759770612843513256202859150575562468252990423011 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-184770413390944098565275601779788557980447406225022851447381427181376822417303697540706451 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH2) = N3.frac (-184770413390944098565275601779788557980447406225022851447381427181376822417303697540706451) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-184770413390944098565275601779788557980447406225022851447381427181376822417303697540706451 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20822163092558443666078070559941923727862820403454944733237816956785680331392106084975578989 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH2)) = N3.frac (20822163092558443666078070559941923727862820403454944733237816956785680331392106084975578989) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20822163092558443666078070559941923727862820403454944733237816956785680331392106084975578989 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20822163092558443666078070559941923727862820403454944733237816956785680331392106084975578989 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH2)) = q11EdgeS004G012082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F03AtanDown ^ 2) 1 4 q11EdgeS004G012082F03AtanH2 q11EdgeS004G012082F03AtanH1 q11EdgeS004G012082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_97fe4ec5b576bb85 : q11EdgeS004G012082F03AtanH0 = N3.frac (1184602448931495062131753844950735776994930961091474602455744287860162113499831793056177711395145742086522069259331) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanH0_exact : hsum (-q11EdgeS004G012082F03AtanDown ^ 2) 0 6 = q11EdgeS004G012082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge8 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (-279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F03AtanH0 = N3.frac (1184602448931495062131753844950735776994930961091474602455744287860162113499831793056177711395145742086522069259331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_97fe4ec5b576bb85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F03AtanH1 = N3.frac (20822163092558443666078070559941923727862820403454944733237816956785680331392106084975578989) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2c58af005e2b4c25
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-279837181132634033041 : Int) * (20822163092558443666078070559941923727862820403454944733237816956785680331392106084975578989 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-5826815424905524420866079949843375441255009299174573608367359790083997150260934766702036906125818106305131375549 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH1) = N3.frac (-5826815424905524420866079949843375441255009299174573608367359790083997150260934766702036906125818106305131375549) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-5826815424905524420866079949843375441255009299174573608367359790083997150260934766702036906125818106305131375549 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1184602448931495062131753844950735776994930961091474602455744287860162113499831793056177711395145742086522069259331 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH1)) = N3.frac (1184602448931495062131753844950735776994930961091474602455744287860162113499831793056177711395145742086522069259331) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1184602448931495062131753844950735776994930961091474602455744287860162113499831793056177711395145742086522069259331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1184602448931495062131753844950735776994930961091474602455744287860162113499831793056177711395145742086522069259331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F03AtanDown ^ 2)) * q11EdgeS004G012082F03AtanH1)) = q11EdgeS004G012082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F03AtanDown ^ 2) 0 5 q11EdgeS004G012082F03AtanH1 q11EdgeS004G012082F03AtanH0 q11EdgeS004G012082F03AtanH1_exact hBridge33
theorem q11EdgeS004G012082F03AtanP0_exact : (q11EdgeS004G012082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa79bdeee6f3c2c2 : q11EdgeS004G012082F03AtanP1 = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanP1_exact : (q11EdgeS004G012082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G012082F03AtanP1 = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_aa79bdeee6f3c2c2
  have hBridge2 : q11EdgeS004G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge10 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (279837181132634033041 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F03AtanP0 * (q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279837181132634033041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (279837181132634033041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F03AtanP0 * (q11EdgeS004G012082F03AtanDown ^ 2)) = q11EdgeS004G012082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03AtanDown ^ 2) 0 q11EdgeS004G012082F03AtanP0 q11EdgeS004G012082F03AtanP1 q11EdgeS004G012082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f2194c59dc95b485 : q11EdgeS004G012082F03AtanP2 = N3.frac (78308847944258628839300381562721079707681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanP2_exact : (q11EdgeS004G012082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G012082F03AtanP2 = N3.frac (78308847944258628839300381562721079707681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f2194c59dc95b485
  have hBridge2 : q11EdgeS004G012082F03AtanP1 = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_aa79bdeee6f3c2c2
  have hBridge3 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge10 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279837181132634033041 : Int) * (279837181132634033041 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (78308847944258628839300381562721079707681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F03AtanP1 * (q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (78308847944258628839300381562721079707681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78308847944258628839300381562721079707681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (78308847944258628839300381562721079707681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F03AtanP1 * (q11EdgeS004G012082F03AtanDown ^ 2)) = q11EdgeS004G012082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03AtanDown ^ 2) 1 q11EdgeS004G012082F03AtanP1 q11EdgeS004G012082F03AtanP2 q11EdgeS004G012082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a70ae2f03b608fdc : q11EdgeS004G012082F03AtanP3 = N3.frac (21913727266465398154956564692457363922187609987076756375487921) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanP3_exact : (q11EdgeS004G012082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G012082F03AtanP3 = N3.frac (21913727266465398154956564692457363922187609987076756375487921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a70ae2f03b608fdc
  have hBridge2 : q11EdgeS004G012082F03AtanP2 = N3.frac (78308847944258628839300381562721079707681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f2194c59dc95b485
  have hBridge3 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge10 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78308847944258628839300381562721079707681 : Int) * (279837181132634033041 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (21913727266465398154956564692457363922187609987076756375487921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F03AtanP2 * (q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (21913727266465398154956564692457363922187609987076756375487921) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21913727266465398154956564692457363922187609987076756375487921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (21913727266465398154956564692457363922187609987076756375487921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F03AtanP2 * (q11EdgeS004G012082F03AtanDown ^ 2)) = q11EdgeS004G012082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03AtanDown ^ 2) 2 q11EdgeS004G012082F03AtanP2 q11EdgeS004G012082F03AtanP3 q11EdgeS004G012082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c9295c1196594eef : q11EdgeS004G012082F03AtanP4 = N3.frac (6132275666357018880037480471149130122015328141850198750767077400300273316410397761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanP4_exact : (q11EdgeS004G012082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G012082F03AtanP4 = N3.frac (6132275666357018880037480471149130122015328141850198750767077400300273316410397761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c9295c1196594eef
  have hBridge2 : q11EdgeS004G012082F03AtanP3 = N3.frac (21913727266465398154956564692457363922187609987076756375487921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a70ae2f03b608fdc
  have hBridge3 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge10 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21913727266465398154956564692457363922187609987076756375487921 : Int) * (279837181132634033041 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (6132275666357018880037480471149130122015328141850198750767077400300273316410397761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F03AtanP3 * (q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (6132275666357018880037480471149130122015328141850198750767077400300273316410397761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6132275666357018880037480471149130122015328141850198750767077400300273316410397761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (6132275666357018880037480471149130122015328141850198750767077400300273316410397761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F03AtanP3 * (q11EdgeS004G012082F03AtanDown ^ 2)) = q11EdgeS004G012082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03AtanDown ^ 2) 3 q11EdgeS004G012082F03AtanP3 q11EdgeS004G012082F03AtanP4 q11EdgeS004G012082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2e2bc4ae33496221 : q11EdgeS004G012082F03AtanP5 = N3.frac (1716038736401593156301582843626076404075741437847117136978996923290494506400237582897059085148426421201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanP5_exact : (q11EdgeS004G012082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G012082F03AtanP5 = N3.frac (1716038736401593156301582843626076404075741437847117136978996923290494506400237582897059085148426421201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e2bc4ae33496221
  have hBridge2 : q11EdgeS004G012082F03AtanP4 = N3.frac (6132275666357018880037480471149130122015328141850198750767077400300273316410397761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c9295c1196594eef
  have hBridge3 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge10 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6132275666357018880037480471149130122015328141850198750767077400300273316410397761 : Int) * (279837181132634033041 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1716038736401593156301582843626076404075741437847117136978996923290494506400237582897059085148426421201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F03AtanP4 * (q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (1716038736401593156301582843626076404075741437847117136978996923290494506400237582897059085148426421201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1716038736401593156301582843626076404075741437847117136978996923290494506400237582897059085148426421201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1716038736401593156301582843626076404075741437847117136978996923290494506400237582897059085148426421201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F03AtanP4 * (q11EdgeS004G012082F03AtanDown ^ 2)) = q11EdgeS004G012082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03AtanDown ^ 2) 4 q11EdgeS004G012082F03AtanP4 q11EdgeS004G012082F03AtanP5 q11EdgeS004G012082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_27bc7258f280c0f0 : q11EdgeS004G012082F03AtanP6 = N3.frac (480211442709029051231852124936228655249272148479396325522980737473954827613777733731284925118593127496112096719730816902241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanP6_exact : (q11EdgeS004G012082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G012082F03AtanP6 = N3.frac (480211442709029051231852124936228655249272148479396325522980737473954827613777733731284925118593127496112096719730816902241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_27bc7258f280c0f0
  have hBridge2 : q11EdgeS004G012082F03AtanP5 = N3.frac (1716038736401593156301582843626076404075741437847117136978996923290494506400237582897059085148426421201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e2bc4ae33496221
  have hBridge3 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16728334679 : Int) * (16728334679 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (279837181132634033041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F03AtanDown ^ 2) = (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanDown) := pow_two q11EdgeS004G012082F03AtanDown
  have hBridge10 : (q11EdgeS004G012082F03AtanDown ^ 2) = N3.frac (279837181132634033041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1716038736401593156301582843626076404075741437847117136978996923290494506400237582897059085148426421201 : Int) * (279837181132634033041 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (480211442709029051231852124936228655249272148479396325522980737473954827613777733731284925118593127496112096719730816902241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F03AtanP5 * (q11EdgeS004G012082F03AtanDown ^ 2)) = N3.frac (480211442709029051231852124936228655249272148479396325522980737473954827613777733731284925118593127496112096719730816902241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (480211442709029051231852124936228655249272148479396325522980737473954827613777733731284925118593127496112096719730816902241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (480211442709029051231852124936228655249272148479396325522980737473954827613777733731284925118593127496112096719730816902241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F03AtanP5 * (q11EdgeS004G012082F03AtanDown ^ 2)) = q11EdgeS004G012082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F03AtanDown ^ 2) 5 q11EdgeS004G012082F03AtanP5 q11EdgeS004G012082F03AtanP6 q11EdgeS004G012082F03AtanP5_exact hBridge19
def q11EdgeS004G012082F03AtanSeries : QI := ⟨((4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Rat) / (6435 * 2 ^ 481)), ((4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS004G012082F03AtanShifted : QI := ⟨((4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Rat) / (6435 * 2 ^ 481)), ((4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS004G012082F03AtanPositive : QI := ⟨((1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627 : Rat) / (122737884521484375 * 2 ^ 481)), ((1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS004G012082F03AtanValue : QI := ⟨((796968596289 : Rat) / 549755813888), ((398484298145 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2c28e66ab9cdeb27 : q11EdgeS004G012082F03AtanSeries.lo = N3.frac (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_500658dad0b75ba8 : q11EdgeS004G012082F03AtanSeries.hi = N3.frac (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanSeries_exact : atser q11EdgeS004G012082F03AtanRatio = q11EdgeS004G012082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082F03AtanRatio q11EdgeS004G012082F03AtanDown q11EdgeS004G012082F03AtanUp q11EdgeS004G012082F03AtanH0 q11EdgeS004G012082F03AtanP6 q11EdgeS004G012082F03AtanSeries
    q11EdgeS004G012082F03AtanDown_exact q11EdgeS004G012082F03AtanUp_exact q11EdgeS004G012082F03AtanH0_exact q11EdgeS004G012082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F03AtanDown = N3.frac (16728334679) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G012082F03AtanUp = N3.frac (133826677433) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082F03AtanH0 = N3.frac (1184602448931495062131753844950735776994930961091474602455744287860162113499831793056177711395145742086522069259331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_97fe4ec5b576bb85
  have hBridge7 : q11EdgeS004G012082F03AtanP6 = N3.frac (480211442709029051231852124936228655249272148479396325522980737473954827613777733731284925118593127496112096719730816902241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_27bc7258f280c0f0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (16728334679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16728334679 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G012082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (16728334679 : Int) * (1184602448931495062131753844950735776994930961091474602455744287860162113499831793056177711395145742086522069259331 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (19816426227289055343175877511580982344870314003637314283508165733367308585821170244448409004718269989605156949689706611639749 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanH0) = N3.frac (19816426227289055343175877511580982344870314003637314283508165733367308585821170244448409004718269989605156949689706611639749) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16728334679 : Int) * (480211442709029051231852124936228655249272148479396325522980737473954827613777733731284925118593127496112096719730816902241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (8033137730322072384140259570970554477079934670916722669231251482134553402051024881375081680091279602384280425228075167930757473115639 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanP6) = N3.frac (8033137730322072384140259570970554477079934670916722669231251482134553402051024881375081680091279602384280425228075167930757473115639) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8033137730322072384140259570970554477079934670916722669231251482134553402051024881375081680091279602384280425228075167930757473115639 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (8033137730322072384140259570970554477079934670916722669231251482134553402051024881375081680091279602384280425228075167930757473115639 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanP6) / (13 : Rat)) = N3.frac (8033137730322072384140259570970554477079934670916722669231251482134553402051024881375081680091279602384280425228075167930757473115639) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((19816426227289055343175877511580982344870314003637314283508165733367308585821170244448409004718269989605156949689706611639749 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (8033137730322072384140259570970554477079934670916722669231251482134553402051024881375081680091279602384280425228075167930757473115639 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanH0) - ((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanP6) / (13 : Rat))) = N3.frac (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((19816426227289055343175877511580982344870314003637314283508165733367308585821170244448409004718269989605156949689706611639749 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (8033137730322072384140259570970554477079934670916722669231251482134553402051024881375081680091279602384280425228075167930757473115639 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4866182205356434465933795637430048660819496403338888742960111015884885816339028050875153758895379570873297416292561042115176937718654328152977961113 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanH0) + ((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanP6) / (13 : Rat))) = N3.frac (4866182205356434465933795637430048660819496403338888742960111015884885816339028050875153758895379570873297416292561042115176937718654328152977961113) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((133826677433 : Int) * 137438953472 - (16728334679 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G012082F03AtanUp - q11EdgeS004G012082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((4866182205356434465933795637430048660819496403338888742960111015884885816339028050875153758895379570873297416292561042115176937718654328152977961113 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanH0) + ((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F03AtanUp - q11EdgeS004G012082F03AtanDown)) = N3.frac (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G012082F03AtanSeries.lo = N3.frac (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2c28e66ab9cdeb27
  have hBridge52 : q11EdgeS004G012082F03AtanSeries.hi = N3.frac (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_500658dad0b75ba8
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanH0) - ((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanP6) / (13 : Rat))) = q11EdgeS004G012082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanH0) + ((q11EdgeS004G012082F03AtanDown * q11EdgeS004G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F03AtanUp - q11EdgeS004G012082F03AtanDown)) = q11EdgeS004G012082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1ec60b7ca9b9b6e7 : q11EdgeS004G012082F03AtanShifted.lo = N3.frac (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31fff3cf01edf1ff : q11EdgeS004G012082F03AtanShifted.hi = N3.frac (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanShifted_exact : atanS q11EdgeS004G012082F03AtanReduced = q11EdgeS004G012082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082F03AtanReduced q11EdgeS004G012082F03AtanRatio q11EdgeS004G012082F03AtanIndex q11EdgeS004G012082F03AtanSeries q11EdgeS004G012082F03AtanShifted
    q11EdgeS004G012082F03AtanIndex_exact q11EdgeS004G012082F03AtanRatio_exact q11EdgeS004G012082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F03AtanSeries.lo = N3.frac (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2c28e66ab9cdeb27
  have hBridge5 : q11EdgeS004G012082F03AtanSeries.hi = N3.frac (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_500658dad0b75ba8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G012082F03AtanSeries.lo) = N3.frac (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G012082F03AtanSeries.hi) = N3.frac (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G012082F03AtanShifted.lo = N3.frac (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1ec60b7ca9b9b6e7
  have hBridge17 : q11EdgeS004G012082F03AtanShifted.hi = N3.frac (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31fff3cf01edf1ff
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G012082F03AtanSeries.lo) = q11EdgeS004G012082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G012082F03AtanSeries.hi) = q11EdgeS004G012082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G012082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_09279bb3bea8f2ad : q11EdgeS004G012082F03AtanPositive.lo = N3.frac (1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad3256e3883894dc : q11EdgeS004G012082F03AtanPositive.hi = N3.frac (1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F03AtanPositive_exact : atanP q11EdgeS004G012082F03AtanMagnitude = q11EdgeS004G012082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082F03AtanMagnitude q11EdgeS004G012082F03AtanReduced q11EdgeS004G012082F03AtanShifted q11EdgeS004G012082F03AtanPositive
    q11EdgeS004G012082F03AtanReduced_exact q11EdgeS004G012082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F03AtanMagnitude = N3.frac (31397785354721214066621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (31397785354721214066621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27576214771371214066620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082F03AtanShifted.lo = N3.frac (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1ec60b7ca9b9b6e7
  have hBridge24 : q11EdgeS004G012082F03AtanShifted.hi = N3.frac (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31fff3cf01edf1ff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (4866182205392975147112250561966649431942616006296433134804039857431068546274398471336167162306348628774415139295557189197491960023359759102041518233 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F03AtanShifted.hi) = N3.frac (1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (4866182205348481659580776785769749803844235554406579607635903460442346877371714843007123244262818240010007049486200604494201143302402878254593478503 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F03AtanShifted.lo) = N3.frac (1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082F03AtanPositive.lo = N3.frac (1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09279bb3bea8f2ad
  have hBridge46 : q11EdgeS004G012082F03AtanPositive.hi = N3.frac (1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad3256e3883894dc
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F03AtanShifted.hi) = q11EdgeS004G012082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F03AtanShifted.lo) = q11EdgeS004G012082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082F03AtanValue_exact : atanI q11EdgeS004G012082F03AtanArgument = q11EdgeS004G012082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082F03AtanArgument q11EdgeS004G012082F03AtanMagnitude q11EdgeS004G012082F03AtanPositive q11EdgeS004G012082F03AtanValue
    q11EdgeS004G012082F03AtanMagnitude_exact q11EdgeS004G012082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F03AtanArgument = N3.frac (31397785354721214066621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (31397785354721214066621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31397785354721214066621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F03AtanPositive.lo = N3.frac (1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09279bb3bea8f2ad
  have hBridge10 : q11EdgeS004G012082F03AtanPositive.hi = N3.frac (1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad3256e3883894dc
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1593937192578 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 598656081736075567558494347438470393755381009636808146191794672022566370006025483076073283639438866651321069769010154277996831048009209980925448199138270408343552 rfl
  have hInt13 : (1110907569360785545007016859642147806296759186881927262122797090213635815182368313388032010348251669169188474542594419840276685663100996547449278894713891211903627 : Int) * 1099511627776 < ((1593937192578 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167657544411515451459319456185454822060820354805982432870807372471653110100526326825132533515009483660472688690700982285579208208896159432296951800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS004G012082F03AtanPositive.lo) = N3.frac (1593937192578) 1099511627776 := root129_rdn_cert (1593937192578 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1593937192580 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 765438523437391187891819619179267932173400796173951692563533265419350645814308977275942037200318668761683764799247608866472249009839963900747149058772085415870463 rfl
  have hInt17 : (1110907569361634190936970592998809292506395612541622768770728354851949348249317592766559395858440388087400407440953571547876815357822588440278603940584904875375989 : Int) * 1099511627776 ≤ (1593937192580 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 875102710199831125994184444657283642800568268838886499068779074868834292242832625263779954129681550109993660463527697103790247065405512475250941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS004G012082F03AtanPositive.hi) = N3.frac (1593937192580) 1099511627776 := root129_rup_cert (1593937192580 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082F03AtanValue.lo = N3.frac (796968596289) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G012082F03AtanValue.hi = N3.frac (398484298145) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1593937192578 : Int) * 549755813888 = (796968596289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082F03AtanPositive.lo) = q11EdgeS004G012082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1593937192580 : Int) * 274877906944 = (398484298145 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082F03AtanPositive.hi) = q11EdgeS004G012082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082F03 : EV := ⟨⟨((5687342210309 : Rat) / 1099511627776), ((5687342210317 : Rat) / 1099511627776)⟩, ⟨((3824177799857 : Rat) / 2199023255552), ((3824177799859 : Rat) / 2199023255552)⟩, ⟨((796968596289 : Rat) / 549755813888), ((398484298145 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G012082F03AtU_exact : edge q11EdgeS004G012082F03U q11EdgeS004G012082Y = q11EdgeS004G012082F03 := by
  refine q11Edge082_exact q11EdgeS004G012082F03U q11EdgeS004G012082Y q11EdgeS004G012082F03LogArgument q11EdgeS004G012082F03AtanArgument q11EdgeS004G012082F03LogValue q11EdgeS004G012082F03AtanValue q11EdgeS004G012082F03
    q11EdgeS004G012082F03LogArgument_exact q11EdgeS004G012082F03AtanArgument_exact q11EdgeS004G012082F03LogValue_exact q11EdgeS004G012082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F03U = N3.frac (31397785354721214066621) (5556984104937970645000) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (5556984104937970645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5556984104937970644999 rfl
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (31397785354721214066621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31397785354721214066621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082F03LogValue.lo = N3.frac (3824177799857) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082F03LogValue.hi = N3.frac (3824177799859) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3824177799857 : Int) * (2199023255552 : Int) = (3824177799857 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.lo) = N3.frac (3824177799857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3824177799859 : Int) * (2199023255552 : Int) = (3824177799859 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.hi) = N3.frac (3824177799859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082F03AtanValue.lo = N3.frac (796968596289) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G012082F03AtanValue.hi = N3.frac (398484298145) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3824177799857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1625154544305 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.lo) - (1 : Rat)) = N3.frac (1625154544305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31397785354721214066621 : Int) * (1625154544305 : Int) * (2443987455498282601357621854208000 : Int) = (10205250710067631485351161433228681 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.lo) - (1 : Rat))) = N3.frac (10205250710067631485351161433228681) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (796968596289 : Int) * (4773412999020083205776605184 : Int) = (4758862099112163086231484375 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082F03AtanValue.lo) = N3.frac (4758862099112163086231484375) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((10205250710067631485351161433228681 : Int) * 4773412999020083205776605184 + (4758862099112163086231484375 : Int) * 2443987455498282601357621854208000) * (2443987455498282601357621854208000 : Int) = (12641788104813058985501681433228681 : Int) * 2443987455498282601357621854208000 * 4773412999020083205776605184 := rfl
  have hBridge57 : ((q11EdgeS004G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F03AtanValue.lo)) = N3.frac (12641788104813058985501681433228681) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3824177799859 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1625154544307 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.hi) - (1 : Rat)) = N3.frac (1625154544307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31397785354721214066621 : Int) * (1625154544307 : Int) * (12219937277491413006788109271040000 : Int) = (51026253550400952997465249594276647 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.hi) - (1 : Rat))) = N3.frac (51026253550400952997465249594276647) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (398484298145 : Int) * (2386706499510041602888302592 : Int) = (2379431049559067145133984375 : Int) * 1111396820987594129 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082F03AtanValue.hi) = N3.frac (2379431049559067145133984375) (2386706499510041602888302592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((51026253550400952997465249594276647 : Int) * 2386706499510041602888302592 + (2379431049559067145133984375 : Int) * 12219937277491413006788109271040000) * (12219937277491413006788109271040000 : Int) = (63208940524143376780551249594276647 : Int) * 12219937277491413006788109271040000 * 2386706499510041602888302592 := rfl
  have hBridge77 : ((q11EdgeS004G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F03AtanValue.hi)) = N3.frac (63208940524143376780551249594276647) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2443987455498282601357621854208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5687342210309 : Int) * 2443987455498282601357621854208000 ≤ (12641788104813058985501681433228681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1209240372081536159134028929171456 rfl
  have hInt80 : (12641788104813058985501681433228681 : Int) * 1099511627776 < ((5687342210309 : Int)+1) * 2443987455498282601357621854208000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1234747083416746442223592925036543 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F03AtanValue.lo))) = N3.frac (5687342210309) 1099511627776 := root129_rdn_cert (5687342210309 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12219937277491413006788109271040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5687342210317 : Int)-1) * 12219937277491413006788109271040000 < (63208940524143376780551249594276647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6358546256869886570810588184707071 rfl
  have hInt84 : (63208940524143376780551249594276647 : Int) * 1099511627776 ≤ (5687342210317 : Int) * 12219937277491413006788109271040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5861391020621526435977521086332928 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F03AtanValue.hi))) = N3.frac (5687342210317) 1099511627776 := root129_rup_cert (5687342210317 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082F03.g.lo = N3.frac (5687342210309) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5687342210309 : Int) * 1099511627776 = (5687342210309 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F03AtanValue.lo))) = q11EdgeS004G012082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082F03.g.hi = N3.frac (5687342210317) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5687342210317 : Int) * 1099511627776 = (5687342210317 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F03AtanValue.hi))) = q11EdgeS004G012082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082F03.l.lo = N3.frac (3824177799857) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3824177799857 : Int) * 2199023255552 = (3824177799857 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.lo) = q11EdgeS004G012082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082F03.l.hi = N3.frac (3824177799859) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3824177799859 : Int) * 2199023255552 = (3824177799859 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F03LogValue.hi) = q11EdgeS004G012082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082F03.a.lo = N3.frac (796968596289) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (796968596289 : Int) * 549755813888 = (796968596289 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G012082F03AtanValue.lo = q11EdgeS004G012082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082F03.a.hi = N3.frac (398484298145) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (398484298145 : Int) * 274877906944 = (398484298145 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G012082F03AtanValue.hi = q11EdgeS004G012082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082F03_exact : edge (q11EdgeS004G012082X + frequencyEdge 3) q11EdgeS004G012082Y = q11EdgeS004G012082F03 := by
  rw [q11EdgeS004G012082F03U_exact]
  exact q11EdgeS004G012082F03AtU_exact

end Li2Lean.P0.Q11Data
end
