/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G001.Coordinates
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
def q11EdgeS003G001082F03U : Rat := ((29678298792842279879661 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082F03LogArgument : Rat := ((881946570439600086805469858734705748641474921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082F03AtanArgument : Rat := ((29678298792842279879661 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082F03U_exact : q11EdgeS003G001082X + frequencyEdge 3 = q11EdgeS003G001082F03U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 2 + (7 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (29678298792842279879661 : Int) * 5043673888841805445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G001082X + frequencyEdge 3) = N3.frac (29678298792842279879661) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082F03U = N3.frac (29678298792842279879661) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29678298792842279879661 : Int) * 5043673888841805445000 = (29678298792842279879661 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X + frequencyEdge 3) = q11EdgeS003G001082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082F03LogArgument_exact : q11EdgeS003G001082F03U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082F03LogArgument := by
  have hBridge1 : q11EdgeS003G001082F03U = N3.frac (29678298792842279879661) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29678298792842279879661 : Int) * (29678298792842279879661 : Int) * (25438646296984620828154076727231648025000000 : Int) = (880801419237223527134847358734705748641474921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082F03U * q11EdgeS003G001082F03U) = N3.frac (880801419237223527134847358734705748641474921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03U ^ 2) = (q11EdgeS003G001082F03U * q11EdgeS003G001082F03U) := pow_two q11EdgeS003G001082F03U
  have hBridge8 : (q11EdgeS003G001082F03U ^ 2) = N3.frac (880801419237223527134847358734705748641474921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((880801419237223527134847358734705748641474921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (881946570439600086805469858734705748641474921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082F03U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (881946570439600086805469858734705748641474921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082F03LogArgument = N3.frac (881946570439600086805469858734705748641474921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (881946570439600086805469858734705748641474921 : Int) * 25438646296984620828154076727231648025000000 = (881946570439600086805469858734705748641474921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082F03U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082F03AtanArgument_exact : q11EdgeS003G001082F03U / q11EdgeS003G001082Y = q11EdgeS003G001082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G001082F03U = N3.frac (29678298792842279879661) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29678298792842279879661 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (29678298792842279879661 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082F03U / q11EdgeS003G001082Y) = N3.frac (29678298792842279879661) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082F03AtanArgument = N3.frac (29678298792842279879661) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29678298792842279879661 : Int) * 1070117377850000000000 = (29678298792842279879661 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082F03U / q11EdgeS003G001082Y) = q11EdgeS003G001082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082F03LogK : Int := 5
def q11EdgeS003G001082F03LogDown : Rat := ((148904608863 : Rat) / 137438953472)
def q11EdgeS003G001082F03LogUp : Rat := ((1191236870905 : Rat) / 1099511627776)
def q11EdgeS003G001082F03LogY : Rat := ((11465655391 : Rat) / 286343562335)
theorem q11EdgeS003G001082F03LogK_exact : logRed q11EdgeS003G001082F03LogArgument = q11EdgeS003G001082F03LogK := by
  have hBridge1 : q11EdgeS003G001082F03LogArgument = N3.frac (881946570439600086805469858734705748641474921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9863665128164717342397188939300429490196519 : Int) * 881946570439600086805469858734705748641474921 + (341968889782500603004863453247364969334798332 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082F03LogArgument.num = (881946570439600086805469858734705748641474921 : Int) ∧ q11EdgeS003G001082F03LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (-9863665128164717342397188939300429490196519) (341968889782500603004863453247364969334798332) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 881946570439600086805469858734705748641474921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (881946570439600086805469858734705748641474921 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 881946570439600086805469858734705748641474921 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (814036681503507866500930455271412736800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (881946570439600086805469858734705748641474921 : Int) * 1 * (814036681503507866500930455271412736800000000 : Int) = (881946570439600086805469858734705748641474921 : Int) * 25438646296984620828154076727231648025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082F03LogArgument / pow2z (5 : Int)) = N3.frac (881946570439600086805469858734705748641474921) (814036681503507866500930455271412736800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (814036681503507866500930455271412736800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814036681503507866500930455271412736799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (881946570439600086805469858734705748641474921 : Int) * 3 ≤ (4 : Int) * 814036681503507866500930455271412736800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610307014695231205587312244881533701275575237 rfl
  have hBridge42 : (q11EdgeS003G001082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (814036681503507866500930455271412736800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814036681503507866500930455271412736799999999 rfl
  have hInt45 : (2 : Int) * 814036681503507866500930455271412736800000000 ≤ (881946570439600086805469858734705748641474921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017766348311784527414548665661291772324424763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G001082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G001082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 881946570439600086805469858734705748641474921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G001082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G001082F03LogDown_exact : rdn (q11EdgeS003G001082F03LogArgument / pow2z q11EdgeS003G001082F03LogK) = q11EdgeS003G001082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F03LogArgument = N3.frac (881946570439600086805469858734705748641474921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (814036681503507866500930455271412736800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881946570439600086805469858734705748641474921 : Int) * 1 * (814036681503507866500930455271412736800000000 : Int) = (881946570439600086805469858734705748641474921 : Int) * 25438646296984620828154076727231648025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F03LogArgument / pow2z q11EdgeS003G001082F03LogK) = N3.frac (881946570439600086805469858734705748641474921) (814036681503507866500930455271412736800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (814036681503507866500930455271412736800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1191236870904 : Int) * 814036681503507866500930455271412736800000000 ≤ (881946570439600086805469858734705748641474921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190570343835705295867248804049860946991005696 rfl
  have hInt18 : (881946570439600086805469858734705748641474921 : Int) * 1099511627776 < ((1191236870904 : Int)+1) * 814036681503507866500930455271412736800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623466337667802570633681651221551789808994303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082F03LogArgument / pow2z q11EdgeS003G001082F03LogK)) = N3.frac (1191236870904) 1099511627776 := root129_rdn_cert (1191236870904 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F03LogDown = N3.frac (148904608863) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191236870904 : Int) * 137438953472 = (148904608863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082F03LogArgument / pow2z q11EdgeS003G001082F03LogK)) = q11EdgeS003G001082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F03LogUp_exact : rup (q11EdgeS003G001082F03LogArgument / pow2z q11EdgeS003G001082F03LogK) = q11EdgeS003G001082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F03LogArgument = N3.frac (881946570439600086805469858734705748641474921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (814036681503507866500930455271412736800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881946570439600086805469858734705748641474921 : Int) * 1 * (814036681503507866500930455271412736800000000 : Int) = (881946570439600086805469858734705748641474921 : Int) * 25438646296984620828154076727231648025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F03LogArgument / pow2z q11EdgeS003G001082F03LogK) = N3.frac (881946570439600086805469858734705748641474921) (814036681503507866500930455271412736800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (814036681503507866500930455271412736800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1191236870905 : Int)-1) * 814036681503507866500930455271412736800000000 < (881946570439600086805469858734705748641474921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190570343835705295867248804049860946991005695 rfl
  have hInt18 : (881946570439600086805469858734705748641474921 : Int) * 1099511627776 ≤ (1191236870905 : Int) * 814036681503507866500930455271412736800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623466337667802570633681651221551789808994304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082F03LogArgument / pow2z q11EdgeS003G001082F03LogK)) = N3.frac (1191236870905) 1099511627776 := root129_rup_cert (1191236870905 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F03LogUp = N3.frac (1191236870905) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191236870905 : Int) * 1099511627776 = (1191236870905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082F03LogArgument / pow2z q11EdgeS003G001082F03LogK)) = q11EdgeS003G001082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F03LogY_exact : logCoordinate q11EdgeS003G001082F03LogDown = q11EdgeS003G001082F03LogY := by
  have hBridge1 : q11EdgeS003G001082F03LogDown = N3.frac (148904608863) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((148904608863 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (11465655391 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082F03LogDown - (1 : Rat)) = N3.frac (11465655391) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((148904608863 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (286343562335 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082F03LogDown + (1 : Rat)) = N3.frac (286343562335) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11465655391 : Int) * 137438953472 * (286343562335 : Int) = (11465655391 : Int) * 137438953472 * (286343562335 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082F03LogDown - (1 : Rat)) / (q11EdgeS003G001082F03LogDown + (1 : Rat))) = N3.frac (11465655391) (286343562335) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082F03LogDown = ((q11EdgeS003G001082F03LogDown - (1 : Rat)) / (q11EdgeS003G001082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082F03LogDown = N3.frac (11465655391) (286343562335) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt23 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11465655391 : Int) * 286343562335 = (11465655391 : Int) * 286343562335 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082F03LogDown = q11EdgeS003G001082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082F03LogH0 : Rat := ((2569447438173233061610426829692905223769597549340207241715956678164044030120998624431131436091097814492623373815294588 : Rat) / 2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125)
def q11EdgeS003G001082F03LogH1 : Rat := ((10450316337806306361360167533190802025983312252999107561470278838844885638705958553295134049223 : Rat) / 31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125)
def q11EdgeS003G001082F03LogH2 : Rat := ((76486621360394050146441753382528937596337703083731442494196657155747808 : Rat) / 381995086122128523525229893900307247262494343002660016001321829336203125)
def q11EdgeS003G001082F03LogH3 : Rat := ((666387499022641491913485530297826620330604319343 : Rat) / 4658895069102717265771753454920078341615933283125)
def q11EdgeS003G001082F03LogH4 : Rat := ((903102143879584843440404 : Rat) / 8117270933379105034570275)
def q11EdgeS003G001082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F03LogP1 : Rat := ((131461253545167362881 : Rat) / 81992635690698030652225)
def q11EdgeS003G001082F03LogP2 : Rat := ((17282061183666778535291353336623936620161 : Rat) / 6722792307507528522037162272611945658897450625)
def q11EdgeS003G001082F03LogP3 : Rat := ((2271921427049113561370617073631756387407801924567056547643841 : Rat) / 551219460493691953138859875758019115818895155847994251084158483890625)
def q11EdgeS003G001082F03LogP4 : Rat := ((298669638756001974374277179803937417190881093998735507016132241320169931991665921 : Rat) / 45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625)
def q11EdgeS003G001082F03LogP5 : Rat := ((39263485106746320154946878806785937391747403141399511184061947166251200557426131350744639221528078401 : Rat) / 3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625)
def q11EdgeS003G001082F03LogP6 : Rat := ((5161626970684880633870780977502553458036062891799019096921043871972699672400655573003713984538399181325919717968585233281 : Rat) / 303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625)
theorem q11EdgeS003G001082F03LogH6_exact : hsum (q11EdgeS003G001082F03LogY ^ 2) 6 0 = q11EdgeS003G001082F03LogH6 := by
  have hBridge1 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt2 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge6 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge8 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082F03LogH5_exact : hsum (q11EdgeS003G001082F03LogY ^ 2) 5 1 = q11EdgeS003G001082F03LogH5 := by
  have hBridge1 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt2 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge6 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge8 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131461253545167362881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 81992635690698030652225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH6)) = q11EdgeS003G001082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 5 0 q11EdgeS003G001082F03LogH6 q11EdgeS003G001082F03LogH5 q11EdgeS003G001082F03LogH6_exact hBridge32
theorem q11EdgeS003G001082F03LogH4_exact : hsum (q11EdgeS003G001082F03LogY ^ 2) 4 2 = q11EdgeS003G001082F03LogH4 := by
  have hBridge1 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt2 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge6 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge8 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F03LogH4 = N3.frac (903102143879584843440404) (8117270933379105034570275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (901918992597678337174475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131461253545167362881 : Int) * (1 : Int) * (901918992597678337174475 : Int) = (131461253545167362881 : Int) * 81992635690698030652225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH5) = N3.frac (131461253545167362881) (901918992597678337174475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (901918992597678337174475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8117270933379105034570275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 901918992597678337174475 + (131461253545167362881 : Int) * 9) * (8117270933379105034570275 : Int) = (903102143879584843440404 : Int) * 9 * 901918992597678337174475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH5)) = N3.frac (903102143879584843440404) (8117270933379105034570275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8117270933379105034570275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8117270933379105034570275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (903102143879584843440404 : Int) * 8117270933379105034570275 = (903102143879584843440404 : Int) * 8117270933379105034570275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH5)) = q11EdgeS003G001082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 4 1 q11EdgeS003G001082F03LogH5 q11EdgeS003G001082F03LogH4 q11EdgeS003G001082F03LogH5_exact hBridge32
theorem q11EdgeS003G001082F03LogH3_exact : hsum (q11EdgeS003G001082F03LogY ^ 2) 3 3 = q11EdgeS003G001082F03LogH3 := by
  have hBridge1 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt2 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge6 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge8 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F03LogH3 = N3.frac (666387499022641491913485530297826620330604319343) (4658895069102717265771753454920078341615933283125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F03LogH4 = N3.frac (903102143879584843440404) (8117270933379105034570275) := rfl
  have hInt19 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8117270933379105034570275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (665556438443245323681679064988582620230847611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131461253545167362881 : Int) * (903102143879584843440404 : Int) * (665556438443245323681679064988582620230847611875 : Int) = (118722939913738318829495044177714299965243924 : Int) * 81992635690698030652225 * 8117270933379105034570275 := rfl
  have hBridge23 : ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH4) = N3.frac (118722939913738318829495044177714299965243924) (665556438443245323681679064988582620230847611875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (665556438443245323681679064988582620230847611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4658895069102717265771753454920078341615933283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 665556438443245323681679064988582620230847611875 + (118722939913738318829495044177714299965243924 : Int) * 7) * (4658895069102717265771753454920078341615933283125 : Int) = (666387499022641491913485530297826620330604319343 : Int) * 7 * 665556438443245323681679064988582620230847611875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH4)) = N3.frac (666387499022641491913485530297826620330604319343) (4658895069102717265771753454920078341615933283125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4658895069102717265771753454920078341615933283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4658895069102717265771753454920078341615933283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (666387499022641491913485530297826620330604319343 : Int) * 4658895069102717265771753454920078341615933283125 = (666387499022641491913485530297826620330604319343 : Int) * 4658895069102717265771753454920078341615933283125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH4)) = q11EdgeS003G001082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 3 2 q11EdgeS003G001082F03LogH4 q11EdgeS003G001082F03LogH3 q11EdgeS003G001082F03LogH4_exact hBridge32
theorem q11EdgeS003G001082F03LogH2_exact : hsum (q11EdgeS003G001082F03LogY ^ 2) 2 4 = q11EdgeS003G001082F03LogH2 := by
  have hBridge1 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt2 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge6 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge8 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F03LogH2 = N3.frac (76486621360394050146441753382528937596337703083731442494196657155747808) (381995086122128523525229893900307247262494343002660016001321829336203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F03LogH3 = N3.frac (666387499022641491913485530297826620330604319343) (4658895069102717265771753454920078341615933283125) := rfl
  have hInt19 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4658895069102717265771753454920078341615933283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381995086122128523525229893900307247262494343002660016001321829336203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131461253545167362881 : Int) * (666387499022641491913485530297826620330604319343 : Int) * (381995086122128523525229893900307247262494343002660016001321829336203125 : Int) = (87604135968345441395774602467488143838834483199439293932291288507183 : Int) * 81992635690698030652225 * 4658895069102717265771753454920078341615933283125 := rfl
  have hBridge23 : ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH3) = N3.frac (87604135968345441395774602467488143838834483199439293932291288507183) (381995086122128523525229893900307247262494343002660016001321829336203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381995086122128523525229893900307247262494343002660016001321829336203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381995086122128523525229893900307247262494343002660016001321829336203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 381995086122128523525229893900307247262494343002660016001321829336203125 + (87604135968345441395774602467488143838834483199439293932291288507183 : Int) * 5) * (381995086122128523525229893900307247262494343002660016001321829336203125 : Int) = (76486621360394050146441753382528937596337703083731442494196657155747808 : Int) * 5 * 381995086122128523525229893900307247262494343002660016001321829336203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH3)) = N3.frac (76486621360394050146441753382528937596337703083731442494196657155747808) (381995086122128523525229893900307247262494343002660016001321829336203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381995086122128523525229893900307247262494343002660016001321829336203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381995086122128523525229893900307247262494343002660016001321829336203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76486621360394050146441753382528937596337703083731442494196657155747808 : Int) * 381995086122128523525229893900307247262494343002660016001321829336203125 = (76486621360394050146441753382528937596337703083731442494196657155747808 : Int) * 381995086122128523525229893900307247262494343002660016001321829336203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH3)) = q11EdgeS003G001082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 2 3 q11EdgeS003G001082F03LogH3 q11EdgeS003G001082F03LogH2 q11EdgeS003G001082F03LogH3_exact hBridge32
theorem q11EdgeS003G001082F03LogH1_exact : hsum (q11EdgeS003G001082F03LogY ^ 2) 1 5 = q11EdgeS003G001082F03LogH1 := by
  have hBridge1 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt2 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge6 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge8 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F03LogH1 = N3.frac (10450316337806306361360167533190802025983312252999107561470278838844885638705958553295134049223) (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F03LogH2 = N3.frac (76486621360394050146441753382528937596337703083731442494196657155747808) (381995086122128523525229893900307247262494343002660016001321829336203125) := rfl
  have hInt19 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381995086122128523525229893900307247262494343002660016001321829336203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131461253545167362881 : Int) * (76486621360394050146441753382528937596337703083731442494196657155747808 : Int) * (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 : Int) = (10055027123471976068719655408522765002396425186595339819455189815889315719888134578856314848 : Int) * 81992635690698030652225 * 381995086122128523525229893900307247262494343002660016001321829336203125 := rfl
  have hBridge23 : ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH2) = N3.frac (10055027123471976068719655408522765002396425186595339819455189815889315719888134578856314848) (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 + (10055027123471976068719655408522765002396425186595339819455189815889315719888134578856314848 : Int) * 3) * (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 : Int) = (10450316337806306361360167533190802025983312252999107561470278838844885638705958553295134049223 : Int) * 3 * 31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH2)) = N3.frac (10450316337806306361360167533190802025983312252999107561470278838844885638705958553295134049223) (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10450316337806306361360167533190802025983312252999107561470278838844885638705958553295134049223 : Int) * 31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 = (10450316337806306361360167533190802025983312252999107561470278838844885638705958553295134049223 : Int) * 31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH2)) = q11EdgeS003G001082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 1 4 q11EdgeS003G001082F03LogH2 q11EdgeS003G001082F03LogH1 q11EdgeS003G001082F03LogH2_exact hBridge32
theorem q11EdgeS003G001082F03LogH0_exact : hsum (q11EdgeS003G001082F03LogY ^ 2) 0 6 = q11EdgeS003G001082F03LogH0 := by
  have hBridge1 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt2 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge6 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge8 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F03LogH0 = N3.frac (2569447438173233061610426829692905223769597549340207241715956678164044030120998624431131436091097814492623373815294588) (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F03LogH1 = N3.frac (10450316337806306361360167533190802025983312252999107561470278838844885638705958553295134049223) (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125) := rfl
  have hInt19 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131461253545167362881 : Int) * (10450316337806306361360167533190802025983312252999107561470278838844885638705958553295134049223 : Int) * (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 : Int) = (1373811685711559704720372007797079092716689365780190069793755530947152256338795697849602366795013378923294157091463 : Int) * 81992635690698030652225 * 31320783932048503155874343633346837782942747483437536664952470947086988968958211256148833203125 := rfl
  have hBridge23 : ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH1) = N3.frac (1373811685711559704720372007797079092716689365780190069793755530947152256338795697849602366795013378923294157091463) (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 + (1373811685711559704720372007797079092716689365780190069793755530947152256338795697849602366795013378923294157091463 : Int) * 1) * (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 : Int) = (2569447438173233061610426829692905223769597549340207241715956678164044030120998624431131436091097814492623373815294588 : Int) * 1 * 2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH1)) = N3.frac (2569447438173233061610426829692905223769597549340207241715956678164044030120998624431131436091097814492623373815294588) (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2569447438173233061610426829692905223769597549340207241715956678164044030120998624431131436091097814492623373815294588 : Int) * 2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 = (2569447438173233061610426829692905223769597549340207241715956678164044030120998624431131436091097814492623373815294588 : Int) * 2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F03LogY ^ 2) * q11EdgeS003G001082F03LogH1)) = q11EdgeS003G001082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 0 5 q11EdgeS003G001082F03LogH1 q11EdgeS003G001082F03LogH0 q11EdgeS003G001082F03LogH1_exact hBridge32
theorem q11EdgeS003G001082F03LogP0_exact : (q11EdgeS003G001082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F03LogP0 := by
  have hBridge1 : q11EdgeS003G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082F03LogP1_exact : (q11EdgeS003G001082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F03LogP1 := by
  have hBridge1 : q11EdgeS003G001082F03LogP1 = N3.frac (131461253545167362881) (81992635690698030652225) := rfl
  have hBridge2 : q11EdgeS003G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt4 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge8 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge10 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (131461253545167362881 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 1 * 81992635690698030652225 := rfl
  have hBridge15 : (q11EdgeS003G001082F03LogP0 * (q11EdgeS003G001082F03LogY ^ 2)) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131461253545167362881 : Int) * 81992635690698030652225 = (131461253545167362881 : Int) * 81992635690698030652225 := rfl
  have hBridge19 : (q11EdgeS003G001082F03LogP0 * (q11EdgeS003G001082F03LogY ^ 2)) = q11EdgeS003G001082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 0 q11EdgeS003G001082F03LogP0 q11EdgeS003G001082F03LogP1 q11EdgeS003G001082F03LogP0_exact hBridge19
theorem q11EdgeS003G001082F03LogP2_exact : (q11EdgeS003G001082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F03LogP2 := by
  have hBridge1 : q11EdgeS003G001082F03LogP2 = N3.frac (17282061183666778535291353336623936620161) (6722792307507528522037162272611945658897450625) := rfl
  have hBridge2 : q11EdgeS003G001082F03LogP1 = N3.frac (131461253545167362881) (81992635690698030652225) := rfl
  have hBridge3 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt4 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge8 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge10 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge9.trans hBridge8
  have hInt11 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6722792307507528522037162272611945658897450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131461253545167362881 : Int) * (131461253545167362881 : Int) * (6722792307507528522037162272611945658897450625 : Int) = (17282061183666778535291353336623936620161 : Int) * 81992635690698030652225 * 81992635690698030652225 := rfl
  have hBridge15 : (q11EdgeS003G001082F03LogP1 * (q11EdgeS003G001082F03LogY ^ 2)) = N3.frac (17282061183666778535291353336623936620161) (6722792307507528522037162272611945658897450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6722792307507528522037162272611945658897450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6722792307507528522037162272611945658897450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17282061183666778535291353336623936620161 : Int) * 6722792307507528522037162272611945658897450625 = (17282061183666778535291353336623936620161 : Int) * 6722792307507528522037162272611945658897450625 := rfl
  have hBridge19 : (q11EdgeS003G001082F03LogP1 * (q11EdgeS003G001082F03LogY ^ 2)) = q11EdgeS003G001082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 1 q11EdgeS003G001082F03LogP1 q11EdgeS003G001082F03LogP2 q11EdgeS003G001082F03LogP1_exact hBridge19
theorem q11EdgeS003G001082F03LogP3_exact : (q11EdgeS003G001082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F03LogP3 := by
  have hBridge1 : q11EdgeS003G001082F03LogP3 = N3.frac (2271921427049113561370617073631756387407801924567056547643841) (551219460493691953138859875758019115818895155847994251084158483890625) := rfl
  have hBridge2 : q11EdgeS003G001082F03LogP2 = N3.frac (17282061183666778535291353336623936620161) (6722792307507528522037162272611945658897450625) := rfl
  have hBridge3 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt4 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge8 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge10 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge9.trans hBridge8
  have hInt11 : (6722792307507528522037162272611945658897450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551219460493691953138859875758019115818895155847994251084158483890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17282061183666778535291353336623936620161 : Int) * (131461253545167362881 : Int) * (551219460493691953138859875758019115818895155847994251084158483890625 : Int) = (2271921427049113561370617073631756387407801924567056547643841 : Int) * 6722792307507528522037162272611945658897450625 * 81992635690698030652225 := rfl
  have hBridge15 : (q11EdgeS003G001082F03LogP2 * (q11EdgeS003G001082F03LogY ^ 2)) = N3.frac (2271921427049113561370617073631756387407801924567056547643841) (551219460493691953138859875758019115818895155847994251084158483890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (551219460493691953138859875758019115818895155847994251084158483890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (551219460493691953138859875758019115818895155847994251084158483890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2271921427049113561370617073631756387407801924567056547643841 : Int) * 551219460493691953138859875758019115818895155847994251084158483890625 = (2271921427049113561370617073631756387407801924567056547643841 : Int) * 551219460493691953138859875758019115818895155847994251084158483890625 := rfl
  have hBridge19 : (q11EdgeS003G001082F03LogP2 * (q11EdgeS003G001082F03LogY ^ 2)) = q11EdgeS003G001082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 2 q11EdgeS003G001082F03LogP2 q11EdgeS003G001082F03LogP3 q11EdgeS003G001082F03LogP2_exact hBridge19
theorem q11EdgeS003G001082F03LogP4_exact : (q11EdgeS003G001082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F03LogP4 := by
  have hBridge1 : q11EdgeS003G001082F03LogP4 = N3.frac (298669638756001974374277179803937417190881093998735507016132241320169931991665921) (45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625) := rfl
  have hBridge2 : q11EdgeS003G001082F03LogP3 = N3.frac (2271921427049113561370617073631756387407801924567056547643841) (551219460493691953138859875758019115818895155847994251084158483890625) := rfl
  have hBridge3 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt4 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge8 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge10 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge9.trans hBridge8
  have hInt11 : (551219460493691953138859875758019115818895155847994251084158483890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2271921427049113561370617073631756387407801924567056547643841 : Int) * (131461253545167362881 : Int) * (45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625 : Int) = (298669638756001974374277179803937417190881093998735507016132241320169931991665921 : Int) * 551219460493691953138859875758019115818895155847994251084158483890625 * 81992635690698030652225 := rfl
  have hBridge15 : (q11EdgeS003G001082F03LogP3 * (q11EdgeS003G001082F03LogY ^ 2)) = N3.frac (298669638756001974374277179803937417190881093998735507016132241320169931991665921) (45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298669638756001974374277179803937417190881093998735507016132241320169931991665921 : Int) * 45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625 = (298669638756001974374277179803937417190881093998735507016132241320169931991665921 : Int) * 45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625 := rfl
  have hBridge19 : (q11EdgeS003G001082F03LogP3 * (q11EdgeS003G001082F03LogY ^ 2)) = q11EdgeS003G001082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 3 q11EdgeS003G001082F03LogP3 q11EdgeS003G001082F03LogP4 q11EdgeS003G001082F03LogP3_exact hBridge19
theorem q11EdgeS003G001082F03LogP5_exact : (q11EdgeS003G001082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F03LogP5 := by
  have hBridge1 : q11EdgeS003G001082F03LogP5 = N3.frac (39263485106746320154946878806785937391747403141399511184061947166251200557426131350744639221528078401) (3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625) := rfl
  have hBridge2 : q11EdgeS003G001082F03LogP4 = N3.frac (298669638756001974374277179803937417190881093998735507016132241320169931991665921) (45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625) := rfl
  have hBridge3 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt4 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge8 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge10 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge9.trans hBridge8
  have hInt11 : (45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298669638756001974374277179803937417190881093998735507016132241320169931991665921 : Int) * (131461253545167362881 : Int) * (3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625 : Int) = (39263485106746320154946878806785937391747403141399511184061947166251200557426131350744639221528078401 : Int) * 45195936409882399936326614189533676454462839081439446846973262549909074991281690124312890625 * 81992635690698030652225 := rfl
  have hBridge15 : (q11EdgeS003G001082F03LogP4 * (q11EdgeS003G001082F03LogY ^ 2)) = N3.frac (39263485106746320154946878806785937391747403141399511184061947166251200557426131350744639221528078401) (3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39263485106746320154946878806785937391747403141399511184061947166251200557426131350744639221528078401 : Int) * 3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625 = (39263485106746320154946878806785937391747403141399511184061947166251200557426131350744639221528078401 : Int) * 3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625 := rfl
  have hBridge19 : (q11EdgeS003G001082F03LogP4 * (q11EdgeS003G001082F03LogY ^ 2)) = q11EdgeS003G001082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 4 q11EdgeS003G001082F03LogP4 q11EdgeS003G001082F03LogP5 q11EdgeS003G001082F03LogP4_exact hBridge19
theorem q11EdgeS003G001082F03LogP6_exact : (q11EdgeS003G001082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F03LogP6 := by
  have hBridge1 : q11EdgeS003G001082F03LogP6 = N3.frac (5161626970684880633870780977502553458036062891799019096921043871972699672400655573003713984538399181325919717968585233281) (303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625) := rfl
  have hBridge2 : q11EdgeS003G001082F03LogP5 = N3.frac (39263485106746320154946878806785937391747403141399511184061947166251200557426131350744639221528078401) (3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625) := rfl
  have hBridge3 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hInt4 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge8 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge10 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge9.trans hBridge8
  have hInt11 : (3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39263485106746320154946878806785937391747403141399511184061947166251200557426131350744639221528078401 : Int) * (131461253545167362881 : Int) * (303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625 : Int) = (5161626970684880633870780977502553458036062891799019096921043871972699672400655573003713984538399181325919717968585233281 : Int) * 3705733948755442282692217110656721709490448571391669627195040292399851194609898742760868446932615874622943837890625 * 81992635690698030652225 := rfl
  have hBridge15 : (q11EdgeS003G001082F03LogP5 * (q11EdgeS003G001082F03LogY ^ 2)) = N3.frac (5161626970684880633870780977502553458036062891799019096921043871972699672400655573003713984538399181325919717968585233281) (303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5161626970684880633870780977502553458036062891799019096921043871972699672400655573003713984538399181325919717968585233281 : Int) * 303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625 = (5161626970684880633870780977502553458036062891799019096921043871972699672400655573003713984538399181325919717968585233281 : Int) * 303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625 := rfl
  have hBridge19 : (q11EdgeS003G001082F03LogP5 * (q11EdgeS003G001082F03LogY ^ 2)) = q11EdgeS003G001082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03LogY ^ 2) 5 q11EdgeS003G001082F03LogP5 q11EdgeS003G001082F03LogP6 q11EdgeS003G001082F03LogP5_exact hBridge19
def q11EdgeS003G001082F03LogPositive : QI := ⟨((1949358222795 : Rat) / 549755813888), ((487339555699 : Rat) / 137438953472)⟩
theorem q11EdgeS003G001082F03LogPositive_exact : logPos q11EdgeS003G001082F03LogArgument q11EdgeS003G001082F03LogK = q11EdgeS003G001082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082F03LogArgument q11EdgeS003G001082F03LogK q11EdgeS003G001082F03LogDown q11EdgeS003G001082F03LogUp q11EdgeS003G001082F03LogY q11EdgeS003G001082F03LogH0 q11EdgeS003G001082F03LogP6 q11EdgeS003G001082F03LogPositive
    q11EdgeS003G001082F03LogDown_exact q11EdgeS003G001082F03LogUp_exact q11EdgeS003G001082F03LogY_exact q11EdgeS003G001082F03LogH0_exact q11EdgeS003G001082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F03LogDown = N3.frac (148904608863) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G001082F03LogUp = N3.frac (1191236870905) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082F03LogY = N3.frac (11465655391) (286343562335) := rfl
  have hBridge7 : q11EdgeS003G001082F03LogH0 = N3.frac (2569447438173233061610426829692905223769597549340207241715956678164044030120998624431131436091097814492623373815294588) (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125) := rfl
  have hBridge8 : q11EdgeS003G001082F03LogP6 = N3.frac (5161626970684880633870780977502553458036062891799019096921043871972699672400655573003713984538399181325919717968585233281) (303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (148904608863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148904608862 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (286343562335 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286343562334 rfl
  have hInt15 : (0 : Int) * 286343562335 ≤ (11465655391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11465655391 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G001082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11465655391 : Int) * (2569447438173233061610426829692905223769597549340207241715956678164044030120998624431131436091097814492623373815294588 : Int) * (735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 : Int) = (29460398871382068844753025521679497653365947483492935654037798777714023416318194260512386458447467623845665115717940631155323908 : Int) * 286343562335 * 2568073626487521501905706457685108144676880859974427051646162922633096877864659828733281833724302801113700079658203125 := rfl
  have hBridge21 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0) = N3.frac (29460398871382068844753025521679497653365947483492935654037798777714023416318194260512386458447467623845665115717940631155323908) (735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (29460398871382068844753025521679497653365947483492935654037798777714023416318194260512386458447467623845665115717940631155323908 : Int) * (735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 : Int) = (58920797742764137689506051043358995306731894966985871308075597555428046832636388521024772916894935247691330231435881262310647816 : Int) * 1 * 735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) = N3.frac (58920797742764137689506051043358995306731894966985871308075597555428046832636388521024772916894935247691330231435881262310647816) (735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (87003456551317285533555151636263710967904211206860751724039393440924641013159025158558230964124715942803619432550770650615613940690843821761474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11465655391 : Int) * (5161626970684880633870780977502553458036062891799019096921043871972699672400655573003713984538399181325919717968585233281 : Int) * (87003456551317285533555151636263710967904211206860751724039393440924641013159025158558230964124715942803619432550770650615613940690843821761474609375 : Int) = (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871 : Int) * 286343562335 * 303842893626956823874827036056066990914647381701754058832137401895414751382449742122847404381212647885889546875084876004518587636962890625 := rfl
  have hBridge31 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) = N3.frac (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871) (87003456551317285533555151636263710967904211206860751724039393440924641013159025158558230964124715942803619432550770650615613940690843821761474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (286343562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (11465655391 : Int) * (11465655391 : Int) * (81992635690698030652225 : Int) = (131461253545167362881 : Int) * 286343562335 * 286343562335 := rfl
  have hBridge36 : (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) = N3.frac (131461253545167362881) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G001082F03LogY ^ 2) = (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogY) := pow_two q11EdgeS003G001082F03LogY
  have hBridge38 : (q11EdgeS003G001082F03LogY ^ 2) = N3.frac (131461253545167362881) (81992635690698030652225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 81992635690698030652225 - (131461253545167362881 : Int) * 1) * (81992635690698030652225 : Int) = (81861174437152863289344 : Int) * 1 * 81992635690698030652225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2)) = N3.frac (81861174437152863289344) (81992635690698030652225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (87003456551317285533555151636263710967904211206860751724039393440924641013159025158558230964124715942803619432550770650615613940690843821761474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (81992635690698030652225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (86863961298302797371490687983081599416367881099377411225176191806561659509479219594942388569613063103986154960565247476022684067595445862400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (81861174437152863289344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871 : Int) * 81992635690698030652225 * (86863961298302797371490687983081599416367881099377411225176191806561659509479219594942388569613063103986154960565247476022684067595445862400000000000 : Int) = (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871 : Int) * 87003456551317285533555151636263710967904211206860751724039393440924641013159025158558230964124715942803619432550770650615613940690843821761474609375 * (81861174437152863289344 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))) = N3.frac (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871) (86863961298302797371490687983081599416367881099377411225176191806561659509479219594942388569613063103986154960565247476022684067595445862400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86863961298302797371490687983081599416367881099377411225176191806561659509479219594942388569613063103986154960565247476022684067595445862400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43431980649151398685745343991540799708183940549688705612588095903280829754739609797471194284806531551993077480282623738011342033797722931200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871 : Int) * (43431980649151398685745343991540799708183940549688705612588095903280829754739609797471194284806531551993077480282623738011342033797722931200000000000 : Int) = (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871 : Int) * 1 * 86863961298302797371490687983081599416367881099377411225176191806561659509479219594942388569613063103986154960565247476022684067595445862400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2)))) = N3.frac (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871) (43431980649151398685745343991540799708183940549688705612588095903280829754739609797471194284806531551993077480282623738011342033797722931200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G001082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G001082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G001082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G001082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1191236870905 : Int) * 137438953472 - (148904608863 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G001082F03LogUp - q11EdgeS003G001082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1191236870904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (148904608863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1191236870904 : Int) = (1 : Int) * 1099511627776 * (148904608863 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G001082F03LogUp - q11EdgeS003G001082F03LogDown) / q11EdgeS003G001082F03LogDown) = N3.frac (1) (1191236870904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (43431980649151398685745343991540799708183940549688705612588095903280829754739609797471194284806531551993077480282623738011342033797722931200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10032787529953973096407174462045924732590490266978090996507850153657871673344849863215845879790308788510400897945286083480620009807273997107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((58920797742764137689506051043358995306731894966985871308075597555428046832636388521024772916894935247691330231435881262310647816 : Int) * 43431980649151398685745343991540799708183940549688705612588095903280829754739609797471194284806531551993077480282623738011342033797722931200000000000 - (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871 : Int) * 735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875) * (10032787529953973096407174462045924732590490266978090996507850153657871673344849863215845879790308788510400897945286083480620009807273997107200000000000 : Int) = (803887616999436279146133667809728458342124679354503667735685072785226141964455742579780783473725113332761323252680859060498010673246139322643496400583 : Int) * 735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 * 43431980649151398685745343991540799708183940549688705612588095903280829754739609797471194284806531551993077480282623738011342033797722931200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))))) = N3.frac (803887616999436279146133667809728458342124679354503667735685072785226141964455742579780783473725113332761323252680859060498010673246139322643496400583) (10032787529953973096407174462045924732590490266978090996507850153657871673344849863215845879790308788510400897945286083480620009807273997107200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G001082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10032787529953973096407174462045924732590490266978090996507850153657871673344849863215845879790308788510400897945286083480620009807273997107200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((803887616999436279146133667809728458342124679354503667735685072785226141964455742579780783473725113332761323252680859060498010673246139322643496400583 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 10032787529953973096407174462045924732590490266978090996507850153657871673344849863215845879790308788510400897945286083480620009807273997107200000000000) * (19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 : Int) = (69482186649848257374754145165364300055906086000961784043503098603780621917316239718907880542849838853206270404211033790943591817727279357043438963121152997251 : Int) * 10032787529953973096407174462045924732590490266978090996507850153657871673344849863215845879790308788510400897945286083480620009807273997107200000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))))) + ((q11EdgeS003G001082F03LogK : Rat) * L2.lo)) = N3.frac (69482186649848257374754145165364300055906086000961784043503098603780621917316239718907880542849838853206270404211033790943591817727279357043438963121152997251) (19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (43431980649151398685745343991540799708183940549688705612588095903280829754739609797471194284806531551993077480282623738011342033797722931200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((58920797742764137689506051043358995306731894966985871308075597555428046832636388521024772916894935247691330231435881262310647816 : Int) * 43431980649151398685745343991540799708183940549688705612588095903280829754739609797471194284806531551993077480282623738011342033797722931200000000000 + (59181436102764100601932017112082401772396876767770472997124718172031297803684510482544227309844787219879517942359708848611290267871 : Int) * 735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875) * (2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000 : Int) = (160777523399887261297591429457348587286943317027314657316608427899036933327215107611648073755193791253638868080194510928967060008686325476211920031397 : Int) * 735351350546999120280589478358367803826500632961455758968953317200555958180933103362458910844158004335115886182103152017529296875 * 43431980649151398685745343991540799708183940549688705612588095903280829754739609797471194284806531551993077480282623738011342033797722931200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))))) = N3.frac (160777523399887261297591429457348587286943317027314657316608427899036933327215107611648073755193791253638868080194510928967060008686325476211920031397) (2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1191236870904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((160777523399887261297591429457348587286943317027314657316608427899036933327215107611648073755193791253638868080194510928967060008686325476211920031397 : Int) * 1191236870904 + (1 : Int) * 2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000) * (2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000 : Int) = (160777523401571693298481452354706401768623791419514211384177895692808940354802895405464101131036750536955901883541683705245562055840354675571920031397 : Int) * 2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000 * 1191236870904 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))))) + ((q11EdgeS003G001082F03LogUp - q11EdgeS003G001082F03LogDown) / q11EdgeS003G001082F03LogDown)) = N3.frac (160777523401571693298481452354706401768623791419514211384177895692808940354802895405464101131036750536955901883541683705245562055840354675571920031397) (2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G001082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((160777523401571693298481452354706401768623791419514211384177895692808940354802895405464101131036750536955901883541683705245562055840354675571920031397 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000) * (19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 : Int) = (69482186649864706959512812219297060633997941762784629771722154965135522336832056096282546715795508557636148168984430477287892216351658389216523345553649813629 : Int) * 2006557505990794619281434892409184946518098053395618199301570030731574334668969972643169175958061757702080179589057216696124001961454799421440000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))))) + ((q11EdgeS003G001082F03LogUp - q11EdgeS003G001082F03LogDown) / q11EdgeS003G001082F03LogDown)) + ((q11EdgeS003G001082F03LogK : Rat) * L2.hi)) = N3.frac (69482186649864706959512812219297060633997941762784629771722154965135522336832056096282546715795508557636148168984430477287892216351658389216523345553649813629) (19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3898716445590 : Int) * 19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 ≤ (69482186649848257374754145165364300055906086000961784043503098603780621917316239718907880542849838853206270404211033790943591817727279357043438963121152997251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2252580756939063333438123965478564650363490263210585327522309360526976709343390543220979041769356825669096775021577510814097356982377978240565505388263243776 rfl
  have hInt114 : (69482186649848257374754145165364300055906086000961784043503098603780621917316239718907880542849838853206270404211033790943591817727279357043438963121152997251 : Int) * 1099511627776 < ((3898716445590 : Int)+1) * 19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17342707387502290370482138655704882092977311039480998650032085470836053902658269345872469942196090026890279978777809370983988599672454047359434494611736756223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))))) + ((q11EdgeS003G001082F03LogK : Rat) * L2.lo))) = N3.frac (3898716445590) 1099511627776 := root129_rdn_cert (3898716445590 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3898716445592 : Int)-1) * 19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 < (69482186649864706959512812219297060633997941762784629771722154965135522336832056096282546715795508557636148168984430477287892216351658389216523345553649813629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743802326739002223149827015354210637464352539181758725982135625384488962080431894225159585947609167815542404208432700432672262159029855598838521100819759103 rfl
  have hInt118 : (69482186649864706959512812219297060633997941762784629771722154965135522336832056096282546715795508557636148168984430477287892216351658389216523345553649813629 : Int) * 1099511627776 ≤ (3898716445592 : Int) * 19595288144441353703920262621183446743340801302691583977554394831363030612001659889093448983965446852559376753799386881798085956654832025600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18851485817702351480770435605829236105876448763509825251572259205978541649921227994868289398017837684743834349590954181365413694495802170001161478899180240896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))))) + ((q11EdgeS003G001082F03LogUp - q11EdgeS003G001082F03LogDown) / q11EdgeS003G001082F03LogDown)) + ((q11EdgeS003G001082F03LogK : Rat) * L2.hi))) = N3.frac (3898716445592) 1099511627776 := root129_rup_cert (3898716445592 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G001082F03LogPositive.lo = N3.frac (1949358222795) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G001082F03LogPositive.hi = N3.frac (487339555699) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3898716445590 : Int) * 549755813888 = (1949358222795 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))))) + ((q11EdgeS003G001082F03LogK : Rat) * L2.lo))) = q11EdgeS003G001082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3898716445592 : Int) * 137438953472 = (487339555699 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F03LogY * q11EdgeS003G001082F03LogP6) / ((1 : Rat) - (q11EdgeS003G001082F03LogY ^ 2))))) + ((q11EdgeS003G001082F03LogUp - q11EdgeS003G001082F03LogDown) / q11EdgeS003G001082F03LogDown)) + ((q11EdgeS003G001082F03LogK : Rat) * L2.hi))) = q11EdgeS003G001082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G001082F03LogValue : QI := ⟨((1949358222795 : Rat) / 549755813888), ((487339555699 : Rat) / 137438953472)⟩
theorem q11EdgeS003G001082F03LogValue_exact : logI q11EdgeS003G001082F03LogArgument = q11EdgeS003G001082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082F03LogArgument q11EdgeS003G001082F03LogK q11EdgeS003G001082F03LogPositive q11EdgeS003G001082F03LogValue q11EdgeS003G001082F03LogK_exact q11EdgeS003G001082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F03LogArgument = N3.frac (881946570439600086805469858734705748641474921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (881946570439600086805469858734705748641474921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881946570439600086805469858734705748641474920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F03LogPositive.lo = N3.frac (1949358222795) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G001082F03LogPositive.hi = N3.frac (487339555699) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G001082F03LogValue.lo = N3.frac (1949358222795) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G001082F03LogValue.hi = N3.frac (487339555699) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1949358222795 : Int) * 549755813888 = (1949358222795 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G001082F03LogPositive.lo = q11EdgeS003G001082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (487339555699 : Int) * 137438953472 = (487339555699 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G001082F03LogPositive.hi = q11EdgeS003G001082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082F03AtanMagnitude : Rat := ((29678298792842279879661 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082F03AtanReduced : Rat := ((1070117377850000000000 : Rat) / 29678298792842279879661)
def q11EdgeS003G001082F03AtanRatio : Rat := ((1070117377850000000000 : Rat) / 29678298792842279879661)
def q11EdgeS003G001082F03AtanDown : Rat := ((19822674275 : Rat) / 549755813888)
def q11EdgeS003G001082F03AtanUp : Rat := ((39645348551 : Rat) / 1099511627776)
def q11EdgeS003G001082F03AtanIndex : Nat := 0
theorem q11EdgeS003G001082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082F03AtanArgument = q11EdgeS003G001082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082F03AtanArgument = N3.frac (29678298792842279879661) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (29678298792842279879661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29678298792842279879661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082F03AtanMagnitude = N3.frac (29678298792842279879661) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29678298792842279879661 : Int) * 1070117377850000000000 = (29678298792842279879661 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082F03AtanArgument = q11EdgeS003G001082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082F03AtanMagnitude = q11EdgeS003G001082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G001082F03AtanMagnitude = N3.frac (29678298792842279879661) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (29678298792842279879661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28608181414992279879660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (29678298792842279879661 : Int) = (1070117377850000000000 : Int) * 1 * (29678298792842279879661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082F03AtanMagnitude) = N3.frac (1070117377850000000000) (29678298792842279879661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082F03AtanReduced = N3.frac (1070117377850000000000) (29678298792842279879661) := rfl
  have hInt14 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 29678298792842279879661 = (1070117377850000000000 : Int) * 29678298792842279879661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082F03AtanMagnitude) = q11EdgeS003G001082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082F03AtanIndex_exact : atIdx q11EdgeS003G001082F03AtanReduced = q11EdgeS003G001082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G001082F03AtanReduced = N3.frac (1070117377850000000000) (29678298792842279879661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29678298792842279879661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29678298792842279879660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1070117377850000000000 : Int) * 8 < (1 : Int) * 29678298792842279879661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21117359770042279879660 rfl
  have hBridge13 : q11EdgeS003G001082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082F03AtanIndex]
theorem q11EdgeS003G001082F03AtanRatio_exact : (q11EdgeS003G001082F03AtanReduced - (q11EdgeS003G001082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082F03AtanReduced * ((q11EdgeS003G001082F03AtanIndex : Rat) / 4)) = q11EdgeS003G001082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G001082F03AtanReduced = N3.frac (1070117377850000000000) (29678298792842279879661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 1 - (0 : Int) * 29678298792842279879661) * (29678298792842279879661 : Int) = (1070117377850000000000 : Int) * 29678298792842279879661 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082F03AtanReduced - ((q11EdgeS003G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1070117377850000000000) (29678298792842279879661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29678298792842279879661 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082F03AtanReduced * ((q11EdgeS003G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082F03AtanReduced * ((q11EdgeS003G001082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1070117377850000000000 : Int) * 1 * (29678298792842279879661 : Int) = (1070117377850000000000 : Int) * 29678298792842279879661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F03AtanReduced - ((q11EdgeS003G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F03AtanReduced * ((q11EdgeS003G001082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1070117377850000000000) (29678298792842279879661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082F03AtanRatio = N3.frac (1070117377850000000000) (29678298792842279879661) := rfl
  have hInt35 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29678298792842279879661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1070117377850000000000 : Int) * 29678298792842279879661 = (1070117377850000000000 : Int) * 29678298792842279879661 := rfl
  have hBridge38 : ((q11EdgeS003G001082F03AtanReduced - ((q11EdgeS003G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F03AtanReduced * ((q11EdgeS003G001082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082F03AtanDown_exact : rdn q11EdgeS003G001082F03AtanRatio = q11EdgeS003G001082F03AtanDown := by
  have hBridge1 : q11EdgeS003G001082F03AtanRatio = N3.frac (1070117377850000000000) (29678298792842279879661) := rfl
  have hInt2 : 0 < (29678298792842279879661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39645348550 : Int) * 29678298792842279879661 ≤ (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17961916155787599158450 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 < ((39645348550 : Int)+1) * 29678298792842279879661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11716382637054680721210 rfl
  have hBridge5 : (rdn q11EdgeS003G001082F03AtanRatio) = N3.frac (39645348550) 1099511627776 := root129_rdn_cert (39645348550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39645348550 : Int) * 549755813888 = (19822674275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082F03AtanRatio) = q11EdgeS003G001082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082F03AtanUp_exact : rup q11EdgeS003G001082F03AtanRatio = q11EdgeS003G001082F03AtanUp := by
  have hBridge1 : q11EdgeS003G001082F03AtanRatio = N3.frac (1070117377850000000000) (29678298792842279879661) := rfl
  have hInt2 : 0 < (29678298792842279879661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39645348551 : Int)-1) * 29678298792842279879661 < (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17961916155787599158449 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 ≤ (39645348551 : Int) * 29678298792842279879661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11716382637054680721211 rfl
  have hBridge5 : (rup q11EdgeS003G001082F03AtanRatio) = N3.frac (39645348551) 1099511627776 := root129_rup_cert (39645348551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F03AtanUp = N3.frac (39645348551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39645348551 : Int) * 1099511627776 = (39645348551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082F03AtanRatio) = q11EdgeS003G001082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082F03AtanH0 : Rat := ((1746801021700644834936368354111983350412276405067647160580833390836849026986732124153026816800549615773213409716752658857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G001082F03AtanH1 : Rat := ((1925892435455060289020043626183012604955714948847968440437943554423672110852380049153918179419551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G001082F03AtanH2 : Rat := ((19113892028354859122385242712984179945167240501185712273876416977284776637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G001082F03AtanH3 : Rat := ((9033906715351369778192327885963929053366618589039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G001082F03AtanH4 : Rat := ((3321009558201515509461359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G001082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F03AtanP1 : Rat := ((392938415412746775625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G001082F03AtanP2 : Rat := ((154400598307080352791256169538834094140625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G001082F03AtanP3 : Rat := ((60669926437564186209255274339939202570120090187735674072265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G001082F03AtanP4 : Rat := ((23839544757584384304340186566373087470601620617376688402934750539597924957275390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G001082F03AtanP5 : Rat := ((9367472941206462428359137415662203987735991806090223287719812209801652442483507120749492740631103515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G001082F03AtanP6 : Rat := ((3680839973939449786593893071595444138168530128857127347397871873659747923156486018100492620888672577180447638034820556640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G001082F03AtanH6_exact : hsum (-q11EdgeS003G001082F03AtanDown ^ 2) 6 0 = q11EdgeS003G001082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge8 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (-392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082F03AtanH5_exact : hsum (-q11EdgeS003G001082F03AtanDown ^ 2) 5 1 = q11EdgeS003G001082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge8 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (-392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-392938415412746775625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH6)) = q11EdgeS003G001082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F03AtanDown ^ 2) 5 0 q11EdgeS003G001082F03AtanH6 q11EdgeS003G001082F03AtanH5 q11EdgeS003G001082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_facfc2c359bbafaa : q11EdgeS003G001082F03AtanH4 = N3.frac (3321009558201515509461359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanH4_exact : hsum (-q11EdgeS003G001082F03AtanDown ^ 2) 4 2 = q11EdgeS003G001082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge8 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (-392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F03AtanH4 = N3.frac (3321009558201515509461359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_facfc2c359bbafaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-392938415412746775625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-392938415412746775625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH5) = N3.frac (-392938415412746775625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-392938415412746775625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321009558201515509461359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH5)) = N3.frac (3321009558201515509461359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321009558201515509461359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321009558201515509461359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH5)) = q11EdgeS003G001082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F03AtanDown ^ 2) 4 1 q11EdgeS003G001082F03AtanH5 q11EdgeS003G001082F03AtanH4 q11EdgeS003G001082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_895deef11b2a0dbf : q11EdgeS003G001082F03AtanH3 = N3.frac (9033906715351369778192327885963929053366618589039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanH3_exact : hsum (-q11EdgeS003G001082F03AtanDown ^ 2) 3 3 = q11EdgeS003G001082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge8 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (-392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F03AtanH3 = N3.frac (9033906715351369778192327885963929053366618589039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_895deef11b2a0dbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F03AtanH4 = N3.frac (3321009558201515509461359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_facfc2c359bbafaa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-392938415412746775625 : Int) * (3321009558201515509461359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1304952233370289741853145209724590107780574375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH4) = N3.frac (-1304952233370289741853145209724590107780574375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1304952233370289741853145209724590107780574375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033906715351369778192327885963929053366618589039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH4)) = N3.frac (9033906715351369778192327885963929053366618589039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033906715351369778192327885963929053366618589039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033906715351369778192327885963929053366618589039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH4)) = q11EdgeS003G001082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F03AtanDown ^ 2) 3 2 q11EdgeS003G001082F03AtanH4 q11EdgeS003G001082F03AtanH3 q11EdgeS003G001082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1de6577781101170 : q11EdgeS003G001082F03AtanH2 = N3.frac (19113892028354859122385242712984179945167240501185712273876416977284776637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanH2_exact : hsum (-q11EdgeS003G001082F03AtanDown ^ 2) 2 4 = q11EdgeS003G001082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge8 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (-392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F03AtanH2 = N3.frac (19113892028354859122385242712984179945167240501185712273876416977284776637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1de6577781101170
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F03AtanH3 = N3.frac (9033906715351369778192327885963929053366618589039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_895deef11b2a0dbf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-392938415412746775625 : Int) * (9033906715351369778192327885963929053366618589039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3549768989716739276780107449546921805446713934119851406820034217374375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH3) = N3.frac (-3549768989716739276780107449546921805446713934119851406820034217374375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3549768989716739276780107449546921805446713934119851406820034217374375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19113892028354859122385242712984179945167240501185712273876416977284776637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH3)) = N3.frac (19113892028354859122385242712984179945167240501185712273876416977284776637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19113892028354859122385242712984179945167240501185712273876416977284776637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19113892028354859122385242712984179945167240501185712273876416977284776637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH3)) = q11EdgeS003G001082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F03AtanDown ^ 2) 2 3 q11EdgeS003G001082F03AtanH3 q11EdgeS003G001082F03AtanH2 q11EdgeS003G001082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_498ecfd4ed0ad83c : q11EdgeS003G001082F03AtanH1 = N3.frac (1925892435455060289020043626183012604955714948847968440437943554423672110852380049153918179419551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanH1_exact : hsum (-q11EdgeS003G001082F03AtanDown ^ 2) 1 5 = q11EdgeS003G001082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge8 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (-392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F03AtanH1 = N3.frac (1925892435455060289020043626183012604955714948847968440437943554423672110852380049153918179419551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_498ecfd4ed0ad83c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F03AtanH2 = N3.frac (19113892028354859122385242712984179945167240501185712273876416977284776637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1de6577781101170
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-392938415412746775625 : Int) * (19113892028354859122385242712984179945167240501185712273876416977284776637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-1502116489198418141089241493419185955319209997292457443957271384658969832494822155864016214625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH2) = N3.frac (-1502116489198418141089241493419185955319209997292457443957271384658969832494822155864016214625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-1502116489198418141089241493419185955319209997292457443957271384658969832494822155864016214625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925892435455060289020043626183012604955714948847968440437943554423672110852380049153918179419551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH2)) = N3.frac (1925892435455060289020043626183012604955714948847968440437943554423672110852380049153918179419551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925892435455060289020043626183012604955714948847968440437943554423672110852380049153918179419551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925892435455060289020043626183012604955714948847968440437943554423672110852380049153918179419551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH2)) = q11EdgeS003G001082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F03AtanDown ^ 2) 1 4 q11EdgeS003G001082F03AtanH2 q11EdgeS003G001082F03AtanH1 q11EdgeS003G001082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d92737d9018f9ac4 : q11EdgeS003G001082F03AtanH0 = N3.frac (1746801021700644834936368354111983350412276405067647160580833390836849026986732124153026816800549615773213409716752658857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanH0_exact : hsum (-q11EdgeS003G001082F03AtanDown ^ 2) 0 6 = q11EdgeS003G001082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge8 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (-392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F03AtanH0 = N3.frac (1746801021700644834936368354111983350412276405067647160580833390836849026986732124153026816800549615773213409716752658857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d92737d9018f9ac4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F03AtanH1 = N3.frac (1925892435455060289020043626183012604955714948847968440437943554423672110852380049153918179419551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_498ecfd4ed0ad83c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-392938415412746775625 : Int) * (1925892435455060289020043626183012604955714948847968440437943554423672110852380049153918179419551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-756757121843107086631632409586209070620191056036330036009318228257225022712160884418720136106162727842154909335244375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH1) = N3.frac (-756757121843107086631632409586209070620191056036330036009318228257225022712160884418720136106162727842154909335244375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-756757121843107086631632409586209070620191056036330036009318228257225022712160884418720136106162727842154909335244375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746801021700644834936368354111983350412276405067647160580833390836849026986732124153026816800549615773213409716752658857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH1)) = N3.frac (1746801021700644834936368354111983350412276405067647160580833390836849026986732124153026816800549615773213409716752658857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746801021700644834936368354111983350412276405067647160580833390836849026986732124153026816800549615773213409716752658857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746801021700644834936368354111983350412276405067647160580833390836849026986732124153026816800549615773213409716752658857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F03AtanDown ^ 2)) * q11EdgeS003G001082F03AtanH1)) = q11EdgeS003G001082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F03AtanDown ^ 2) 0 5 q11EdgeS003G001082F03AtanH1 q11EdgeS003G001082F03AtanH0 q11EdgeS003G001082F03AtanH1_exact hBridge33
theorem q11EdgeS003G001082F03AtanP0_exact : (q11EdgeS003G001082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa530a1bf90cdf39 : q11EdgeS003G001082F03AtanP1 = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanP1_exact : (q11EdgeS003G001082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G001082F03AtanP1 = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa530a1bf90cdf39
  have hBridge2 : q11EdgeS003G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge10 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (392938415412746775625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F03AtanP0 * (q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (392938415412746775625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (392938415412746775625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F03AtanP0 * (q11EdgeS003G001082F03AtanDown ^ 2)) = q11EdgeS003G001082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03AtanDown ^ 2) 0 q11EdgeS003G001082F03AtanP0 q11EdgeS003G001082F03AtanP1 q11EdgeS003G001082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_74eb5b70edc45e49 : q11EdgeS003G001082F03AtanP2 = N3.frac (154400598307080352791256169538834094140625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanP2_exact : (q11EdgeS003G001082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G001082F03AtanP2 = N3.frac (154400598307080352791256169538834094140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_74eb5b70edc45e49
  have hBridge2 : q11EdgeS003G001082F03AtanP1 = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa530a1bf90cdf39
  have hBridge3 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge10 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (392938415412746775625 : Int) * (392938415412746775625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (154400598307080352791256169538834094140625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F03AtanP1 * (q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (154400598307080352791256169538834094140625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154400598307080352791256169538834094140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (154400598307080352791256169538834094140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F03AtanP1 * (q11EdgeS003G001082F03AtanDown ^ 2)) = q11EdgeS003G001082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03AtanDown ^ 2) 1 q11EdgeS003G001082F03AtanP1 q11EdgeS003G001082F03AtanP2 q11EdgeS003G001082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7825586bf0d20de7 : q11EdgeS003G001082F03AtanP3 = N3.frac (60669926437564186209255274339939202570120090187735674072265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanP3_exact : (q11EdgeS003G001082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G001082F03AtanP3 = N3.frac (60669926437564186209255274339939202570120090187735674072265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7825586bf0d20de7
  have hBridge2 : q11EdgeS003G001082F03AtanP2 = N3.frac (154400598307080352791256169538834094140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_74eb5b70edc45e49
  have hBridge3 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge10 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154400598307080352791256169538834094140625 : Int) * (392938415412746775625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (60669926437564186209255274339939202570120090187735674072265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F03AtanP2 * (q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (60669926437564186209255274339939202570120090187735674072265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60669926437564186209255274339939202570120090187735674072265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (60669926437564186209255274339939202570120090187735674072265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F03AtanP2 * (q11EdgeS003G001082F03AtanDown ^ 2)) = q11EdgeS003G001082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03AtanDown ^ 2) 2 q11EdgeS003G001082F03AtanP2 q11EdgeS003G001082F03AtanP3 q11EdgeS003G001082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f50b774195677030 : q11EdgeS003G001082F03AtanP4 = N3.frac (23839544757584384304340186566373087470601620617376688402934750539597924957275390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanP4_exact : (q11EdgeS003G001082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G001082F03AtanP4 = N3.frac (23839544757584384304340186566373087470601620617376688402934750539597924957275390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f50b774195677030
  have hBridge2 : q11EdgeS003G001082F03AtanP3 = N3.frac (60669926437564186209255274339939202570120090187735674072265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7825586bf0d20de7
  have hBridge3 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge10 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60669926437564186209255274339939202570120090187735674072265625 : Int) * (392938415412746775625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (23839544757584384304340186566373087470601620617376688402934750539597924957275390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F03AtanP3 * (q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (23839544757584384304340186566373087470601620617376688402934750539597924957275390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23839544757584384304340186566373087470601620617376688402934750539597924957275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (23839544757584384304340186566373087470601620617376688402934750539597924957275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F03AtanP3 * (q11EdgeS003G001082F03AtanDown ^ 2)) = q11EdgeS003G001082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03AtanDown ^ 2) 3 q11EdgeS003G001082F03AtanP3 q11EdgeS003G001082F03AtanP4 q11EdgeS003G001082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_acf7fa287bb05740 : q11EdgeS003G001082F03AtanP5 = N3.frac (9367472941206462428359137415662203987735991806090223287719812209801652442483507120749492740631103515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanP5_exact : (q11EdgeS003G001082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G001082F03AtanP5 = N3.frac (9367472941206462428359137415662203987735991806090223287719812209801652442483507120749492740631103515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_acf7fa287bb05740
  have hBridge2 : q11EdgeS003G001082F03AtanP4 = N3.frac (23839544757584384304340186566373087470601620617376688402934750539597924957275390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f50b774195677030
  have hBridge3 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge10 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23839544757584384304340186566373087470601620617376688402934750539597924957275390625 : Int) * (392938415412746775625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9367472941206462428359137415662203987735991806090223287719812209801652442483507120749492740631103515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F03AtanP4 * (q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (9367472941206462428359137415662203987735991806090223287719812209801652442483507120749492740631103515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9367472941206462428359137415662203987735991806090223287719812209801652442483507120749492740631103515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9367472941206462428359137415662203987735991806090223287719812209801652442483507120749492740631103515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F03AtanP4 * (q11EdgeS003G001082F03AtanDown ^ 2)) = q11EdgeS003G001082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03AtanDown ^ 2) 4 q11EdgeS003G001082F03AtanP4 q11EdgeS003G001082F03AtanP5 q11EdgeS003G001082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bbf09e3a44e9f3fb : q11EdgeS003G001082F03AtanP6 = N3.frac (3680839973939449786593893071595444138168530128857127347397871873659747923156486018100492620888672577180447638034820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanP6_exact : (q11EdgeS003G001082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G001082F03AtanP6 = N3.frac (3680839973939449786593893071595444138168530128857127347397871873659747923156486018100492620888672577180447638034820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bbf09e3a44e9f3fb
  have hBridge2 : q11EdgeS003G001082F03AtanP5 = N3.frac (9367472941206462428359137415662203987735991806090223287719812209801652442483507120749492740631103515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_acf7fa287bb05740
  have hBridge3 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19822674275 : Int) * (19822674275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (392938415412746775625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F03AtanDown ^ 2) = (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanDown) := pow_two q11EdgeS003G001082F03AtanDown
  have hBridge10 : (q11EdgeS003G001082F03AtanDown ^ 2) = N3.frac (392938415412746775625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9367472941206462428359137415662203987735991806090223287719812209801652442483507120749492740631103515625 : Int) * (392938415412746775625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3680839973939449786593893071595444138168530128857127347397871873659747923156486018100492620888672577180447638034820556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F03AtanP5 * (q11EdgeS003G001082F03AtanDown ^ 2)) = N3.frac (3680839973939449786593893071595444138168530128857127347397871873659747923156486018100492620888672577180447638034820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3680839973939449786593893071595444138168530128857127347397871873659747923156486018100492620888672577180447638034820556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3680839973939449786593893071595444138168530128857127347397871873659747923156486018100492620888672577180447638034820556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F03AtanP5 * (q11EdgeS003G001082F03AtanDown ^ 2)) = q11EdgeS003G001082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F03AtanDown ^ 2) 5 q11EdgeS003G001082F03AtanP5 q11EdgeS003G001082F03AtanP6 q11EdgeS003G001082F03AtanP5_exact hBridge19
def q11EdgeS003G001082F03AtanSeries : QI := ⟨((136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Rat) / (9009 * 2 ^ 507)), ((136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G001082F03AtanShifted : QI := ⟨((136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Rat) / (9009 * 2 ^ 507)), ((136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G001082F03AtanPositive : QI := ⟨((552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721 : Rat) / (859165191650390625 * 2 ^ 507)), ((552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G001082F03AtanValue : QI := ⟨((1687480645529 : Rat) / 1099511627776), ((1687480645531 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d895beeb23a6c1b0 : q11EdgeS003G001082F03AtanSeries.lo = N3.frac (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51100558aaa4f064 : q11EdgeS003G001082F03AtanSeries.hi = N3.frac (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanSeries_exact : atser q11EdgeS003G001082F03AtanRatio = q11EdgeS003G001082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082F03AtanRatio q11EdgeS003G001082F03AtanDown q11EdgeS003G001082F03AtanUp q11EdgeS003G001082F03AtanH0 q11EdgeS003G001082F03AtanP6 q11EdgeS003G001082F03AtanSeries
    q11EdgeS003G001082F03AtanDown_exact q11EdgeS003G001082F03AtanUp_exact q11EdgeS003G001082F03AtanH0_exact q11EdgeS003G001082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F03AtanDown = N3.frac (19822674275) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G001082F03AtanUp = N3.frac (39645348551) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082F03AtanH0 = N3.frac (1746801021700644834936368354111983350412276405067647160580833390836849026986732124153026816800549615773213409716752658857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d92737d9018f9ac4
  have hBridge7 : q11EdgeS003G001082F03AtanP6 = N3.frac (3680839973939449786593893071595444138168530128857127347397871873659747923156486018100492620888672577180447638034820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bbf09e3a44e9f3fb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (19822674275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19822674275 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (19822674275 : Int) * (1746801021700644834936368354111983350412276405067647160580833390836849026986732124153026816800549615773213409716752658857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (34626267676409089120404770234979702829445742138923929004822480114602627929308675643764310844777392674448811690877307967262504803675 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanH0) = N3.frac (34626267676409089120404770234979702829445742138923929004822480114602627929308675643764310844777392674448811690877307967262504803675) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19822674275 : Int) * (3680839973939449786593893071595444138168530128857127347397871873659747923156486018100492620888672577180447638034820556640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (72964091861801201692369004062415743724872867799858613419662782979741135259338752190397819440917217534572811427457349002361297607421875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanP6) = N3.frac (72964091861801201692369004062415743724872867799858613419662782979741135259338752190397819440917217534572811427457349002361297607421875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (72964091861801201692369004062415743724872867799858613419662782979741135259338752190397819440917217534572811427457349002361297607421875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (72964091861801201692369004062415743724872867799858613419662782979741135259338752190397819440917217534572811427457349002361297607421875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanP6) / (13 : Rat)) = N3.frac (72964091861801201692369004062415743724872867799858613419662782979741135259338752190397819440917217534572811427457349002361297607421875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((34626267676409089120404770234979702829445742138923929004822480114602627929308675643764310844777392674448811690877307967262504803675 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (72964091861801201692369004062415743724872867799858613419662782979741135259338752190397819440917217534572811427457349002361297607421875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanH0) - ((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanP6) / (13 : Rat))) = N3.frac (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((34626267676409089120404770234979702829445742138923929004822480114602627929308675643764310844777392674448811690877307967262504803675 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (72964091861801201692369004062415743724872867799858613419662782979741135259338752190397819440917217534572811427457349002361297607421875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (136046914350419797999930411718848191800168769959604093496947803917050544783781808570348080378796146889785186932808004204062955266101427158483562263685848975 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanH0) + ((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanP6) / (13 : Rat))) = N3.frac (136046914350419797999930411718848191800168769959604093496947803917050544783781808570348080378796146889785186932808004204062955266101427158483562263685848975) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39645348551 : Int) * 549755813888 - (19822674275 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G001082F03AtanUp - q11EdgeS003G001082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((136046914350419797999930411718848191800168769959604093496947803917050544783781808570348080378796146889785186932808004204062955266101427158483562263685848975 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanH0) + ((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F03AtanUp - q11EdgeS003G001082F03AtanDown)) = N3.frac (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082F03AtanSeries.lo = N3.frac (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d895beeb23a6c1b0
  have hBridge52 : q11EdgeS003G001082F03AtanSeries.hi = N3.frac (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51100558aaa4f064
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanH0) - ((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanP6) / (13 : Rat))) = q11EdgeS003G001082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanH0) + ((q11EdgeS003G001082F03AtanDown * q11EdgeS003G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F03AtanUp - q11EdgeS003G001082F03AtanDown)) = q11EdgeS003G001082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_665a74ea2d0aa722 : q11EdgeS003G001082F03AtanShifted.lo = N3.frac (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a7897698e325c1a : q11EdgeS003G001082F03AtanShifted.hi = N3.frac (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanShifted_exact : atanS q11EdgeS003G001082F03AtanReduced = q11EdgeS003G001082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082F03AtanReduced q11EdgeS003G001082F03AtanRatio q11EdgeS003G001082F03AtanIndex q11EdgeS003G001082F03AtanSeries q11EdgeS003G001082F03AtanShifted
    q11EdgeS003G001082F03AtanIndex_exact q11EdgeS003G001082F03AtanRatio_exact q11EdgeS003G001082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F03AtanSeries.lo = N3.frac (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d895beeb23a6c1b0
  have hBridge5 : q11EdgeS003G001082F03AtanSeries.hi = N3.frac (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51100558aaa4f064
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082F03AtanSeries.lo) = N3.frac (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082F03AtanSeries.hi) = N3.frac (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082F03AtanShifted.lo = N3.frac (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_665a74ea2d0aa722
  have hBridge17 : q11EdgeS003G001082F03AtanShifted.hi = N3.frac (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7897698e325c1a
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082F03AtanSeries.lo) = q11EdgeS003G001082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082F03AtanSeries.hi) = q11EdgeS003G001082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7c3f853f74767e39 : q11EdgeS003G001082F03AtanPositive.lo = N3.frac (552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_670679e0f1b9b0bc : q11EdgeS003G001082F03AtanPositive.hi = N3.frac (552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F03AtanPositive_exact : atanP q11EdgeS003G001082F03AtanMagnitude = q11EdgeS003G001082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082F03AtanMagnitude q11EdgeS003G001082F03AtanReduced q11EdgeS003G001082F03AtanShifted q11EdgeS003G001082F03AtanPositive
    q11EdgeS003G001082F03AtanReduced_exact q11EdgeS003G001082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F03AtanMagnitude = N3.frac (29678298792842279879661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (29678298792842279879661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28608181414992279879660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082F03AtanShifted.lo = N3.frac (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_665a74ea2d0aa722
  have hBridge24 : q11EdgeS003G001082F03AtanShifted.hi = N3.frac (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7897698e325c1a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (136046914353852883045071619484047997640403954926460675609651505711251001943115911841225432487153548950637115542204840241962461157906247814354498318657085327 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F03AtanShifted.hi) = N3.frac (552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (136046914350419797898802180398391726254545330329095872694274009146446506584129191360426866909352636353893809187696740701145038627645541441210803779799130225 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F03AtanShifted.lo) = N3.frac (552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082F03AtanPositive.lo = N3.frac (552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c3f853f74767e39
  have hBridge46 : q11EdgeS003G001082F03AtanPositive.hi = N3.frac (552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_670679e0f1b9b0bc
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F03AtanShifted.hi) = q11EdgeS003G001082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F03AtanShifted.lo) = q11EdgeS003G001082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082F03AtanValue_exact : atanI q11EdgeS003G001082F03AtanArgument = q11EdgeS003G001082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082F03AtanArgument q11EdgeS003G001082F03AtanMagnitude q11EdgeS003G001082F03AtanPositive q11EdgeS003G001082F03AtanValue
    q11EdgeS003G001082F03AtanMagnitude_exact q11EdgeS003G001082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F03AtanArgument = N3.frac (29678298792842279879661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (29678298792842279879661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29678298792842279879661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F03AtanPositive.lo = N3.frac (552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c3f853f74767e39
  have hBridge10 : q11EdgeS003G001082F03AtanPositive.hi = N3.frac (552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_670679e0f1b9b0bc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1687480645529 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 125089501668445079885299138813670659957738755778707640226078439894231729244702468442442543698383140124532711790333316995463864125648379070620124130274385742201263275114496 rfl
  have hInt13 : (552488762677386696913529238629292870267251095336924793549501492492383860543076296923311013233567963889117446128201060478883382606485859738336950999056657826779569573538721 : Int) * 1099511627776 < ((1687480645529 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234895556760953627474916022059374271222921988762332041029475416736359937891646567994854578637604049228156962737317912005049298279403885407131788773200814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G001082F03AtanPositive.lo) = N3.frac (1687480645529) 1099511627776 := root129_rdn_cert (1687480645529 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1687480645531 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125089514251547496236928233923137260923294257237326306571881665681637085317418975191305862020975344857320946419193851722442979914954202747082435941713727210190240871350271 rfl
  have hInt17 : (552488762677714101428332459732678750769408866754899790211952485325349497425819932341183683404901193808389589465645089780903619474212760518839823373396711315115289587274847 : Int) * 1099511627776 ≤ (1687480645531 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234895544177851211123286926949907670257366487303713374683672190948954581818930061245991260315011844495368728108457377278070182490098061730669476961761472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G001082F03AtanPositive.hi) = N3.frac (1687480645531) 1099511627776 := root129_rup_cert (1687480645531 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082F03AtanValue.lo = N3.frac (1687480645529) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G001082F03AtanValue.hi = N3.frac (1687480645531) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687480645529 : Int) * 1099511627776 = (1687480645529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082F03AtanPositive.lo) = q11EdgeS003G001082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687480645531 : Int) * 1099511627776 = (1687480645531 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082F03AtanPositive.hi) = q11EdgeS003G001082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082F03 : EV := ⟨⟨((2679376594749 : Rat) / 549755813888), ((5358753189505 : Rat) / 1099511627776)⟩, ⟨((1949358222795 : Rat) / 1099511627776), ((487339555699 : Rat) / 274877906944)⟩, ⟨((1687480645529 : Rat) / 1099511627776), ((1687480645531 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G001082F03AtU_exact : edge q11EdgeS003G001082F03U q11EdgeS003G001082Y = q11EdgeS003G001082F03 := by
  refine q11Edge082_exact q11EdgeS003G001082F03U q11EdgeS003G001082Y q11EdgeS003G001082F03LogArgument q11EdgeS003G001082F03AtanArgument q11EdgeS003G001082F03LogValue q11EdgeS003G001082F03AtanValue q11EdgeS003G001082F03
    q11EdgeS003G001082F03LogArgument_exact q11EdgeS003G001082F03AtanArgument_exact q11EdgeS003G001082F03LogValue_exact q11EdgeS003G001082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F03U = N3.frac (29678298792842279879661) (5043673888841805445000) := rfl
  have hBridge5 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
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
  have hInt17 : 0 < (5043673888841805445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5043673888841805444999 rfl
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (29678298792842279879661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29678298792842279879661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082F03LogValue.lo = N3.frac (1949358222795) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G001082F03LogValue.hi = N3.frac (487339555699) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1949358222795 : Int) * (1099511627776 : Int) = (1949358222795 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.lo) = N3.frac (1949358222795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (487339555699 : Int) * (274877906944 : Int) = (487339555699 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.hi) = N3.frac (487339555699) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082F03AtanValue.lo = N3.frac (1687480645529) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G001082F03AtanValue.hi = N3.frac (1687480645531) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1949358222795 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (849846595019 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.lo) - (1 : Rat)) = N3.frac (849846595019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29678298792842279879661 : Int) * (849846595019 : Int) * (5545578087491761588190650040320000 : Int) = (25222001175053509604830913922008559 : Int) * 5043673888841805445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.lo) - (1 : Rat))) = N3.frac (25222001175053509604830913922008559) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (1687480645529 : Int) * (8664965761705877481547890688 : Int) = (2821566193072060634582265625 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082F03AtanValue.lo) = N3.frac (2821566193072060634582265625) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25222001175053509604830913922008559 : Int) * 8664965761705877481547890688 + (2821566193072060634582265625 : Int) * 5545578087491761588190650040320000) * (5545578087491761588190650040320000 : Int) = (27027803538619628410963563922008559 : Int) * 5545578087491761588190650040320000 * 8664965761705877481547890688 := rfl
  have hBridge57 : ((q11EdgeS003G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F03AtanValue.lo)) = N3.frac (27027803538619628410963563922008559) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((487339555699 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212461648755 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.hi) - (1 : Rat)) = N3.frac (212461648755) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (277278904374588079409532502016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29678298792842279879661 : Int) * (212461648755 : Int) * (277278904374588079409532502016000 : Int) = (1261100058754159395181187810094411 : Int) * 5043673888841805445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.hi) - (1 : Rat))) = N3.frac (1261100058754159395181187810094411) (277278904374588079409532502016000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (1687480645531 : Int) * (8664965761705877481547890688 : Int) = (2821566193075404751388046875 : Int) * 1008734777768361089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082F03AtanValue.hi) = N3.frac (2821566193075404751388046875) (8664965761705877481547890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (277278904374588079409532502016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8664965761705877481547890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (277278904374588079409532502016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1261100058754159395181187810094411 : Int) * 8664965761705877481547890688 + (2821566193075404751388046875 : Int) * 277278904374588079409532502016000) * (277278904374588079409532502016000 : Int) = (1351390176932572347225605310094411 : Int) * 277278904374588079409532502016000 * 8664965761705877481547890688 := rfl
  have hBridge77 : ((q11EdgeS003G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F03AtanValue.hi)) = N3.frac (1351390176932572347225605310094411) (277278904374588079409532502016000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5545578087491761588190650040320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5358753189498 : Int) * 5545578087491761588190650040320000 ≤ (27027803538619628410963563922008559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 904204727556538047135116934774784 rfl
  have hInt80 : (27027803538619628410963563922008559 : Int) * 1099511627776 < ((5358753189498 : Int)+1) * 5545578087491761588190650040320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4641373359935223541055533105545215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F03AtanValue.lo))) = N3.frac (5358753189498) 1099511627776 := root129_rdn_cert (5358753189498 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (277278904374588079409532502016000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5358753189505 : Int)-1) * 277278904374588079409532502016000 < (1351390176932572347225605310094411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130779190900447809021772809895935 rfl
  have hInt84 : (1351390176932572347225605310094411 : Int) * 1099511627776 ≤ (5358753189505 : Int) * 277278904374588079409532502016000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146499713474140270387759692120064 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F03AtanValue.hi))) = N3.frac (5358753189505) 1099511627776 := root129_rup_cert (5358753189505 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082F03.g.lo = N3.frac (2679376594749) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5358753189498 : Int) * 549755813888 = (2679376594749 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F03AtanValue.lo))) = q11EdgeS003G001082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082F03.g.hi = N3.frac (5358753189505) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5358753189505 : Int) * 1099511627776 = (5358753189505 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F03AtanValue.hi))) = q11EdgeS003G001082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082F03.l.lo = N3.frac (1949358222795) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1949358222795 : Int) * 1099511627776 = (1949358222795 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.lo) = q11EdgeS003G001082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082F03.l.hi = N3.frac (487339555699) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (487339555699 : Int) * 274877906944 = (487339555699 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F03LogValue.hi) = q11EdgeS003G001082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082F03.a.lo = N3.frac (1687480645529) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687480645529 : Int) * 1099511627776 = (1687480645529 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G001082F03AtanValue.lo = q11EdgeS003G001082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082F03.a.hi = N3.frac (1687480645531) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687480645531 : Int) * 1099511627776 = (1687480645531 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G001082F03AtanValue.hi = q11EdgeS003G001082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082F03_exact : edge (q11EdgeS003G001082X + frequencyEdge 3) q11EdgeS003G001082Y = q11EdgeS003G001082F03 := by
  rw [q11EdgeS003G001082F03U_exact]
  exact q11EdgeS003G001082F03AtU_exact

end Li2Lean.P0.Q11Data
end
