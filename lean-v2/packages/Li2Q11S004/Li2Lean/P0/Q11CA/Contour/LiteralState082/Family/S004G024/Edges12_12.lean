/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082F03U : Rat := ((32506544769880079402949 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082F03LogArgument : Rat := ((1079958649227833151856849958003057068309896601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082F03AtanArgument : Rat := ((1413328033473046930563 : Rat) / 209794193650000000000)
theorem q11EdgeS004G024082F03U_exact : q11EdgeS004G024082X + frequencyEdge 3 = q11EdgeS004G024082F03U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 2 + (7 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (32506544769880079402949 : Int) * 5887976825446319005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G024082X + frequencyEdge 3) = N3.frac (32506544769880079402949) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082F03U = N3.frac (32506544769880079402949) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32506544769880079402949 : Int) * 5887976825446319005000 = (32506544769880079402949 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X + frequencyEdge 3) = q11EdgeS004G024082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082F03LogArgument_exact : q11EdgeS004G024082F03U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082F03LogArgument := by
  have hBridge1 : q11EdgeS004G024082F03U = N3.frac (32506544769880079402949) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32506544769880079402949 : Int) * (32506544769880079402949 : Int) * (34668271096992912541193318904224190025000000 : Int) = (1056675452876217944386247458003057068309896601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082F03U * q11EdgeS004G024082F03U) = N3.frac (1056675452876217944386247458003057068309896601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03U ^ 2) = (q11EdgeS004G024082F03U * q11EdgeS004G024082F03U) := pow_two q11EdgeS004G024082F03U
  have hBridge8 : (q11EdgeS004G024082F03U ^ 2) = N3.frac (1056675452876217944386247458003057068309896601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1056675452876217944386247458003057068309896601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (1079958649227833151856849958003057068309896601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082F03U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (1079958649227833151856849958003057068309896601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082F03LogArgument = N3.frac (1079958649227833151856849958003057068309896601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1079958649227833151856849958003057068309896601 : Int) * 34668271096992912541193318904224190025000000 = (1079958649227833151856849958003057068309896601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082F03U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082F03AtanArgument_exact : q11EdgeS004G024082F03U / q11EdgeS004G024082Y = q11EdgeS004G024082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G024082F03U = N3.frac (32506544769880079402949) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (209794193650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32506544769880079402949 : Int) * 1177595365089263801 * (209794193650000000000 : Int) = (1413328033473046930563 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082F03U / q11EdgeS004G024082Y) = N3.frac (1413328033473046930563) (209794193650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082F03AtanArgument = N3.frac (1413328033473046930563) (209794193650000000000) := rfl
  have hInt10 : (209794193650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (209794193650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413328033473046930563 : Int) * 209794193650000000000 = (1413328033473046930563 : Int) * 209794193650000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082F03U / q11EdgeS004G024082Y) = q11EdgeS004G024082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082F03LogK : Int := 5
def q11EdgeS004G024082F03LogDown : Rat := ((1070347480897 : Rat) / 1099511627776)
def q11EdgeS004G024082F03LogUp : Rat := ((535173740449 : Rat) / 549755813888)
def q11EdgeS004G024082F03LogY : Rat := ((-29164146879 : Rat) / 2169859108673)
theorem q11EdgeS004G024082F03LogK_exact : logRed q11EdgeS004G024082F03LogArgument = q11EdgeS004G024082F03LogK := by
  have hBridge1 : q11EdgeS004G024082F03LogArgument = N3.frac (1079958649227833151856849958003057068309896601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7159381416168492419478615232471483235663401 : Int) * 1079958649227833151856849958003057068309896601 + (-223023405519141309266352737349061887764816718 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082F03LogArgument.num = (1079958649227833151856849958003057068309896601 : Int) ∧ q11EdgeS004G024082F03LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (7159381416168492419478615232471483235663401) (-223023405519141309266352737349061887764816718) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1079958649227833151856849958003057068309896601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1079958649227833151856849958003057068309896601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1079958649227833151856849958003057068309896601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109384675103773201318186204935174080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1079958649227833151856849958003057068309896601 : Int) * 1 * (1109384675103773201318186204935174080800000000 : Int) = (1079958649227833151856849958003057068309896601 : Int) * 34668271096992912541193318904224190025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082F03LogArgument / pow2z (5 : Int)) = N3.frac (1079958649227833151856849958003057068309896601) (1109384675103773201318186204935174080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1109384675103773201318186204935174080800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1109384675103773201318186204935174080799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1079958649227833151856849958003057068309896601 : Int) * 3 ≤ (4 : Int) * 1109384675103773201318186204935174080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197662752731593349702194945731525118270310197 rfl
  have hBridge42 : (q11EdgeS004G024082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1109384675103773201318186204935174080800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1109384675103773201318186204935174080799999999 rfl
  have hInt45 : (2 : Int) * 1109384675103773201318186204935174080800000000 ≤ (1079958649227833151856849958003057068309896601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1021106597475953052934177464138823043329689803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G024082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1079958649227833151856849958003057068309896601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G024082F03LogDown_exact : rdn (q11EdgeS004G024082F03LogArgument / pow2z q11EdgeS004G024082F03LogK) = q11EdgeS004G024082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F03LogArgument = N3.frac (1079958649227833151856849958003057068309896601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1109384675103773201318186204935174080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1079958649227833151856849958003057068309896601 : Int) * 1 * (1109384675103773201318186204935174080800000000 : Int) = (1079958649227833151856849958003057068309896601 : Int) * 34668271096992912541193318904224190025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F03LogArgument / pow2z q11EdgeS004G024082F03LogK) = N3.frac (1079958649227833151856849958003057068309896601) (1109384675103773201318186204935174080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1109384675103773201318186204935174080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1070347480897 : Int) * 1109384675103773201318186204935174080800000000 ≤ (1079958649227833151856849958003057068309896601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204596192923850054198348989189302498159589376 rfl
  have hInt18 : (1079958649227833151856849958003057068309896601 : Int) * 1099511627776 < ((1070347480897 : Int)+1) * 1109384675103773201318186204935174080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 904788482179923147119837215745871582640410623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082F03LogArgument / pow2z q11EdgeS004G024082F03LogK)) = N3.frac (1070347480897) 1099511627776 := root129_rdn_cert (1070347480897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F03LogDown = N3.frac (1070347480897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1070347480897 : Int) * 1099511627776 = (1070347480897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082F03LogArgument / pow2z q11EdgeS004G024082F03LogK)) = q11EdgeS004G024082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F03LogUp_exact : rup (q11EdgeS004G024082F03LogArgument / pow2z q11EdgeS004G024082F03LogK) = q11EdgeS004G024082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F03LogArgument = N3.frac (1079958649227833151856849958003057068309896601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1109384675103773201318186204935174080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1079958649227833151856849958003057068309896601 : Int) * 1 * (1109384675103773201318186204935174080800000000 : Int) = (1079958649227833151856849958003057068309896601 : Int) * 34668271096992912541193318904224190025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F03LogArgument / pow2z q11EdgeS004G024082F03LogK) = N3.frac (1079958649227833151856849958003057068309896601) (1109384675103773201318186204935174080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1109384675103773201318186204935174080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1070347480898 : Int)-1) * 1109384675103773201318186204935174080800000000 < (1079958649227833151856849958003057068309896601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204596192923850054198348989189302498159589375 rfl
  have hInt18 : (1079958649227833151856849958003057068309896601 : Int) * 1099511627776 ≤ (1070347480898 : Int) * 1109384675103773201318186204935174080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 904788482179923147119837215745871582640410624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082F03LogArgument / pow2z q11EdgeS004G024082F03LogK)) = N3.frac (1070347480898) 1099511627776 := root129_rup_cert (1070347480898 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F03LogUp = N3.frac (535173740449) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1070347480898 : Int) * 549755813888 = (535173740449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082F03LogArgument / pow2z q11EdgeS004G024082F03LogK)) = q11EdgeS004G024082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F03LogY_exact : logCoordinate q11EdgeS004G024082F03LogDown = q11EdgeS004G024082F03LogY := by
  have hBridge1 : q11EdgeS004G024082F03LogDown = N3.frac (1070347480897) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1070347480897 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-29164146879 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082F03LogDown - (1 : Rat)) = N3.frac (-29164146879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1070347480897 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2169859108673 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082F03LogDown + (1 : Rat)) = N3.frac (2169859108673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29164146879 : Int) * 1099511627776 * (2169859108673 : Int) = (-29164146879 : Int) * 1099511627776 * (2169859108673 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082F03LogDown - (1 : Rat)) / (q11EdgeS004G024082F03LogDown + (1 : Rat))) = N3.frac (-29164146879) (2169859108673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082F03LogDown = ((q11EdgeS004G024082F03LogDown - (1 : Rat)) / (q11EdgeS004G024082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082F03LogDown = N3.frac (-29164146879) (2169859108673) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt23 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29164146879 : Int) * 2169859108673 = (-29164146879 : Int) * 2169859108673 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082F03LogDown = q11EdgeS004G024082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082F03LogH0 : Rat := ((127263598345137670070089129003141829349049097345563407307333809374003216273673555436093846851693396462670325036563505810355604 : Rat) / 127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695)
def q11EdgeS004G024082F03LogH1 : Rat := ((27030996127394139234303731493180048552061032160266896911250361686418315921323145340244304955620890647 : Rat) / 81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365)
def q11EdgeS004G024082F03LogH2 : Rat := ((1148253933646361138709968518528418559318396082343069689773518636279031353504 : Rat) / 5740528835137535305709757548810249204299636099162547983569944119378139379895)
def q11EdgeS004G024082F03LogH3 : Rat := ((243882058762707477053339212826833769882878885102135 : Rat) / 1706934543475928741280140471541887461788898698574157)
def q11EdgeS004G024082F03LogH4 : Rat := ((51798828993571665230995988 : Rat) / 466120566597627416358271971)
def q11EdgeS004G024082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F03LogP1 : Rat := ((850547463179885440641 : Rat) / 4708288551491186023820929)
def q11EdgeS004G024082F03LogP2 : Rat := ((723430987121738579368038059320606734490881 : Rat) / 22167981084102970665975850279764772231024658423041)
def q11EdgeS004G024082F03LogP3 : Rat := ((615312390882115122722456455302214439254479270710267221481294721 : Rat) / 104373251547955187376541046342004530987266110893864508792180802170511625089)
def q11EdgeS004G024082F03LogP4 : Rat := ((523352393127933090271215500722290260597838720317072724427691071080864264626272156161 : Rat) / 491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681)
def q11EdgeS004G024082F03LogP5 : Rat := ((445136050324085600212272430294621079247199224147197699644958953724499340988838945955685765539210647939201 : Rat) / 2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649)
def q11EdgeS004G024082F03LogP6 : Rat := ((378609338373064829613123066101521890759511120246476754993287824475482326068318768869094044760808962420625909164925290462467841 : Rat) / 10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921)
theorem q11EdgeS004G024082F03LogH6_exact : hsum (q11EdgeS004G024082F03LogY ^ 2) 6 0 = q11EdgeS004G024082F03LogH6 := by
  have hBridge1 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt2 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge6 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge8 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082F03LogH5_exact : hsum (q11EdgeS004G024082F03LogY ^ 2) 5 1 = q11EdgeS004G024082F03LogH5 := by
  have hBridge1 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt2 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge6 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge8 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (850547463179885440641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4708288551491186023820929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH6)) = q11EdgeS004G024082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 5 0 q11EdgeS004G024082F03LogH6 q11EdgeS004G024082F03LogH5 q11EdgeS004G024082F03LogH6_exact hBridge32
theorem q11EdgeS004G024082F03LogH4_exact : hsum (q11EdgeS004G024082F03LogY ^ 2) 4 2 = q11EdgeS004G024082F03LogH4 := by
  have hBridge1 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt2 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge6 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge8 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F03LogH4 = N3.frac (51798828993571665230995988) (466120566597627416358271971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51791174066403046262030219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (850547463179885440641 : Int) * (1 : Int) * (51791174066403046262030219 : Int) = (850547463179885440641 : Int) * 4708288551491186023820929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH5) = N3.frac (850547463179885440641) (51791174066403046262030219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51791174066403046262030219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (466120566597627416358271971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51791174066403046262030219 + (850547463179885440641 : Int) * 9) * (466120566597627416358271971 : Int) = (51798828993571665230995988 : Int) * 9 * 51791174066403046262030219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH5)) = N3.frac (51798828993571665230995988) (466120566597627416358271971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (466120566597627416358271971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (466120566597627416358271971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51798828993571665230995988 : Int) * 466120566597627416358271971 = (51798828993571665230995988 : Int) * 466120566597627416358271971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH5)) = q11EdgeS004G024082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 4 1 q11EdgeS004G024082F03LogH5 q11EdgeS004G024082F03LogH4 q11EdgeS004G024082F03LogH5_exact hBridge32
theorem q11EdgeS004G024082F03LogH3_exact : hsum (q11EdgeS004G024082F03LogY ^ 2) 3 3 = q11EdgeS004G024082F03LogH3 := by
  have hBridge1 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt2 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge6 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge8 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F03LogH3 = N3.frac (243882058762707477053339212826833769882878885102135) (1706934543475928741280140471541887461788898698574157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F03LogH4 = N3.frac (51798828993571665230995988) (466120566597627416358271971) := rfl
  have hInt19 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (466120566597627416358271971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243847791925132677325734353077412494541271242653451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (850547463179885440641 : Int) * (51798828993571665230995988 : Int) * (243847791925132677325734353077412494541271242653451 : Int) = (4895262510685675372122821345896477372520349812 : Int) * 4708288551491186023820929 * 466120566597627416358271971 := rfl
  have hBridge23 : ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH4) = N3.frac (4895262510685675372122821345896477372520349812) (243847791925132677325734353077412494541271242653451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243847791925132677325734353077412494541271242653451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1706934543475928741280140471541887461788898698574157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 243847791925132677325734353077412494541271242653451 + (4895262510685675372122821345896477372520349812 : Int) * 7) * (1706934543475928741280140471541887461788898698574157 : Int) = (243882058762707477053339212826833769882878885102135 : Int) * 7 * 243847791925132677325734353077412494541271242653451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH4)) = N3.frac (243882058762707477053339212826833769882878885102135) (1706934543475928741280140471541887461788898698574157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1706934543475928741280140471541887461788898698574157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1706934543475928741280140471541887461788898698574157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (243882058762707477053339212826833769882878885102135 : Int) * 1706934543475928741280140471541887461788898698574157 = (243882058762707477053339212826833769882878885102135 : Int) * 1706934543475928741280140471541887461788898698574157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH4)) = q11EdgeS004G024082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 3 2 q11EdgeS004G024082F03LogH4 q11EdgeS004G024082F03LogH3 q11EdgeS004G024082F03LogH4_exact hBridge32
theorem q11EdgeS004G024082F03LogH2_exact : hsum (q11EdgeS004G024082F03LogY ^ 2) 2 4 = q11EdgeS004G024082F03LogH2 := by
  have hBridge1 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt2 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge6 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge8 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F03LogH2 = N3.frac (1148253933646361138709968518528418559318396082343069689773518636279031353504) (5740528835137535305709757548810249204299636099162547983569944119378139379895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F03LogH3 = N3.frac (243882058762707477053339212826833769882878885102135) (1706934543475928741280140471541887461788898698574157) := rfl
  have hInt19 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1706934543475928741280140471541887461788898698574157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1148105767027507061141951509762049840859927219832509596713988823875627875979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (850547463179885440641 : Int) * (243882058762707477053339212826833769882878885102135 : Int) * (1148105767027507061141951509762049840859927219832509596713988823875627875979 : Int) = (29633323770815513603401753273743691693772502112018611905962480680695505 : Int) * 4708288551491186023820929 * 1706934543475928741280140471541887461788898698574157 := rfl
  have hBridge23 : ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH3) = N3.frac (29633323770815513603401753273743691693772502112018611905962480680695505) (1148105767027507061141951509762049840859927219832509596713988823875627875979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1148105767027507061141951509762049840859927219832509596713988823875627875979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5740528835137535305709757548810249204299636099162547983569944119378139379895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1148105767027507061141951509762049840859927219832509596713988823875627875979 + (29633323770815513603401753273743691693772502112018611905962480680695505 : Int) * 5) * (5740528835137535305709757548810249204299636099162547983569944119378139379895 : Int) = (1148253933646361138709968518528418559318396082343069689773518636279031353504 : Int) * 5 * 1148105767027507061141951509762049840859927219832509596713988823875627875979 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH3)) = N3.frac (1148253933646361138709968518528418559318396082343069689773518636279031353504) (5740528835137535305709757548810249204299636099162547983569944119378139379895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5740528835137535305709757548810249204299636099162547983569944119378139379895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5740528835137535305709757548810249204299636099162547983569944119378139379895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1148253933646361138709968518528418559318396082343069689773518636279031353504 : Int) * 5740528835137535305709757548810249204299636099162547983569944119378139379895 = (1148253933646361138709968518528418559318396082343069689773518636279031353504 : Int) * 5740528835137535305709757548810249204299636099162547983569944119378139379895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH3)) = q11EdgeS004G024082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 2 3 q11EdgeS004G024082F03LogH3 q11EdgeS004G024082F03LogH2 q11EdgeS004G024082F03LogH3_exact hBridge32
theorem q11EdgeS004G024082F03LogH1_exact : hsum (q11EdgeS004G024082F03LogY ^ 2) 1 5 = q11EdgeS004G024082F03LogH1 := by
  have hBridge1 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt2 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge6 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge8 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F03LogH1 = N3.frac (27030996127394139234303731493180048552061032160266896911250361686418315921323145340244304955620890647) (81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F03LogH2 = N3.frac (1148253933646361138709968518528418559318396082343069689773518636279031353504) (5740528835137535305709757548810249204299636099162547983569944119378139379895) := rfl
  have hInt19 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5740528835137535305709757548810249204299636099162547983569944119378139379895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27028066193983091523392131616983406723736176862239427183961885542823672429975544253272287790582822455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (850547463179885440641 : Int) * (1148253933646361138709968518528418559318396082343069689773518636279031353504 : Int) * (27028066193983091523392131616983406723736176862239427183961885542823672429975544253272287790582822455 : Int) = (976644470349236970533292065547276108285099342489909096158714531547830449200362324005721679356064 : Int) * 4708288551491186023820929 * 5740528835137535305709757548810249204299636099162547983569944119378139379895 := rfl
  have hBridge23 : ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH2) = N3.frac (976644470349236970533292065547276108285099342489909096158714531547830449200362324005721679356064) (27028066193983091523392131616983406723736176862239427183961885542823672429975544253272287790582822455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27028066193983091523392131616983406723736176862239427183961885542823672429975544253272287790582822455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27028066193983091523392131616983406723736176862239427183961885542823672429975544253272287790582822455 + (976644470349236970533292065547276108285099342489909096158714531547830449200362324005721679356064 : Int) * 3) * (81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365 : Int) = (27030996127394139234303731493180048552061032160266896911250361686418315921323145340244304955620890647 : Int) * 3 * 27028066193983091523392131616983406723736176862239427183961885542823672429975544253272287790582822455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH2)) = N3.frac (27030996127394139234303731493180048552061032160266896911250361686418315921323145340244304955620890647) (81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27030996127394139234303731493180048552061032160266896911250361686418315921323145340244304955620890647 : Int) * 81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365 = (27030996127394139234303731493180048552061032160266896911250361686418315921323145340244304955620890647 : Int) * 81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH2)) = q11EdgeS004G024082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 1 4 q11EdgeS004G024082F03LogH2 q11EdgeS004G024082F03LogH1 q11EdgeS004G024082F03LogH2_exact hBridge32
theorem q11EdgeS004G024082F03LogH0_exact : hsum (q11EdgeS004G024082F03LogY ^ 2) 0 6 = q11EdgeS004G024082F03LogH0 := by
  have hBridge1 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt2 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge6 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge8 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F03LogH0 = N3.frac (127263598345137670070089129003141829349049097345563407307333809374003216273673555436093846851693396462670325036563505810355604) (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F03LogH1 = N3.frac (27030996127394139234303731493180048552061032160266896911250361686418315921323145340244304955620890647) (81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365) := rfl
  have hInt19 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (850547463179885440641 : Int) * (27030996127394139234303731493180048552061032160266896911250361686418315921323145340244304955620890647 : Int) * (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 : Int) = (7663715061126797525382420233400375060217858748404563789873804724420497781948630498961808422494536265712974141593490194909 : Int) * 4708288551491186023820929 * 81084198581949274570176394850950220171208530586718281551885656628471017289926632759816863371748467365 := rfl
  have hBridge23 : ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH1) = N3.frac (7663715061126797525382420233400375060217858748404563789873804724420497781948630498961808422494536265712974141593490194909) (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 + (7663715061126797525382420233400375060217858748404563789873804724420497781948630498961808422494536265712974141593490194909 : Int) * 1) * (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 : Int) = (127263598345137670070089129003141829349049097345563407307333809374003216273673555436093846851693396462670325036563505810355604 : Int) * 1 * 127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH1)) = N3.frac (127263598345137670070089129003141829349049097345563407307333809374003216273673555436093846851693396462670325036563505810355604) (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127263598345137670070089129003141829349049097345563407307333809374003216273673555436093846851693396462670325036563505810355604 : Int) * 127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 = (127263598345137670070089129003141829349049097345563407307333809374003216273673555436093846851693396462670325036563505810355604 : Int) * 127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F03LogY ^ 2) * q11EdgeS004G024082F03LogH1)) = q11EdgeS004G024082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 0 5 q11EdgeS004G024082F03LogH1 q11EdgeS004G024082F03LogH0 q11EdgeS004G024082F03LogH1_exact hBridge32
theorem q11EdgeS004G024082F03LogP0_exact : (q11EdgeS004G024082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F03LogP0 := by
  have hBridge1 : q11EdgeS004G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082F03LogP1_exact : (q11EdgeS004G024082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F03LogP1 := by
  have hBridge1 : q11EdgeS004G024082F03LogP1 = N3.frac (850547463179885440641) (4708288551491186023820929) := rfl
  have hBridge2 : q11EdgeS004G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt4 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge8 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge10 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (850547463179885440641 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 1 * 4708288551491186023820929 := rfl
  have hBridge15 : (q11EdgeS004G024082F03LogP0 * (q11EdgeS004G024082F03LogY ^ 2)) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (850547463179885440641 : Int) * 4708288551491186023820929 = (850547463179885440641 : Int) * 4708288551491186023820929 := rfl
  have hBridge19 : (q11EdgeS004G024082F03LogP0 * (q11EdgeS004G024082F03LogY ^ 2)) = q11EdgeS004G024082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 0 q11EdgeS004G024082F03LogP0 q11EdgeS004G024082F03LogP1 q11EdgeS004G024082F03LogP0_exact hBridge19
theorem q11EdgeS004G024082F03LogP2_exact : (q11EdgeS004G024082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F03LogP2 := by
  have hBridge1 : q11EdgeS004G024082F03LogP2 = N3.frac (723430987121738579368038059320606734490881) (22167981084102970665975850279764772231024658423041) := rfl
  have hBridge2 : q11EdgeS004G024082F03LogP1 = N3.frac (850547463179885440641) (4708288551491186023820929) := rfl
  have hBridge3 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt4 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge8 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge10 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge9.trans hBridge8
  have hInt11 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22167981084102970665975850279764772231024658423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (850547463179885440641 : Int) * (850547463179885440641 : Int) * (22167981084102970665975850279764772231024658423041 : Int) = (723430987121738579368038059320606734490881 : Int) * 4708288551491186023820929 * 4708288551491186023820929 := rfl
  have hBridge15 : (q11EdgeS004G024082F03LogP1 * (q11EdgeS004G024082F03LogY ^ 2)) = N3.frac (723430987121738579368038059320606734490881) (22167981084102970665975850279764772231024658423041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22167981084102970665975850279764772231024658423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22167981084102970665975850279764772231024658423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (723430987121738579368038059320606734490881 : Int) * 22167981084102970665975850279764772231024658423041 = (723430987121738579368038059320606734490881 : Int) * 22167981084102970665975850279764772231024658423041 := rfl
  have hBridge19 : (q11EdgeS004G024082F03LogP1 * (q11EdgeS004G024082F03LogY ^ 2)) = q11EdgeS004G024082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 1 q11EdgeS004G024082F03LogP1 q11EdgeS004G024082F03LogP2 q11EdgeS004G024082F03LogP1_exact hBridge19
theorem q11EdgeS004G024082F03LogP3_exact : (q11EdgeS004G024082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F03LogP3 := by
  have hBridge1 : q11EdgeS004G024082F03LogP3 = N3.frac (615312390882115122722456455302214439254479270710267221481294721) (104373251547955187376541046342004530987266110893864508792180802170511625089) := rfl
  have hBridge2 : q11EdgeS004G024082F03LogP2 = N3.frac (723430987121738579368038059320606734490881) (22167981084102970665975850279764772231024658423041) := rfl
  have hBridge3 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt4 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge8 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge10 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge9.trans hBridge8
  have hInt11 : (22167981084102970665975850279764772231024658423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (104373251547955187376541046342004530987266110893864508792180802170511625089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (723430987121738579368038059320606734490881 : Int) * (850547463179885440641 : Int) * (104373251547955187376541046342004530987266110893864508792180802170511625089 : Int) = (615312390882115122722456455302214439254479270710267221481294721 : Int) * 22167981084102970665975850279764772231024658423041 * 4708288551491186023820929 := rfl
  have hBridge15 : (q11EdgeS004G024082F03LogP2 * (q11EdgeS004G024082F03LogY ^ 2)) = N3.frac (615312390882115122722456455302214439254479270710267221481294721) (104373251547955187376541046342004530987266110893864508792180802170511625089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104373251547955187376541046342004530987266110893864508792180802170511625089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (104373251547955187376541046342004530987266110893864508792180802170511625089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (615312390882115122722456455302214439254479270710267221481294721 : Int) * 104373251547955187376541046342004530987266110893864508792180802170511625089 = (615312390882115122722456455302214439254479270710267221481294721 : Int) * 104373251547955187376541046342004530987266110893864508792180802170511625089 := rfl
  have hBridge19 : (q11EdgeS004G024082F03LogP2 * (q11EdgeS004G024082F03LogY ^ 2)) = q11EdgeS004G024082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 2 q11EdgeS004G024082F03LogP2 q11EdgeS004G024082F03LogP3 q11EdgeS004G024082F03LogP2_exact hBridge19
theorem q11EdgeS004G024082F03LogP4_exact : (q11EdgeS004G024082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F03LogP4 := by
  have hBridge1 : q11EdgeS004G024082F03LogP4 = N3.frac (523352393127933090271215500722290260597838720317072724427691071080864264626272156161) (491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681) := rfl
  have hBridge2 : q11EdgeS004G024082F03LogP3 = N3.frac (615312390882115122722456455302214439254479270710267221481294721) (104373251547955187376541046342004530987266110893864508792180802170511625089) := rfl
  have hBridge3 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt4 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge8 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge10 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge9.trans hBridge8
  have hInt11 : (104373251547955187376541046342004530987266110893864508792180802170511625089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (615312390882115122722456455302214439254479270710267221481294721 : Int) * (850547463179885440641 : Int) * (491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681 : Int) = (523352393127933090271215500722290260597838720317072724427691071080864264626272156161 : Int) * 104373251547955187376541046342004530987266110893864508792180802170511625089 * 4708288551491186023820929 := rfl
  have hBridge15 : (q11EdgeS004G024082F03LogP3 * (q11EdgeS004G024082F03LogY ^ 2)) = N3.frac (523352393127933090271215500722290260597838720317072724427691071080864264626272156161) (491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (523352393127933090271215500722290260597838720317072724427691071080864264626272156161 : Int) * 491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681 = (523352393127933090271215500722290260597838720317072724427691071080864264626272156161 : Int) * 491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681 := rfl
  have hBridge19 : (q11EdgeS004G024082F03LogP3 * (q11EdgeS004G024082F03LogY ^ 2)) = q11EdgeS004G024082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 3 q11EdgeS004G024082F03LogP3 q11EdgeS004G024082F03LogP4 q11EdgeS004G024082F03LogP3_exact hBridge19
theorem q11EdgeS004G024082F03LogP5_exact : (q11EdgeS004G024082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F03LogP5 := by
  have hBridge1 : q11EdgeS004G024082F03LogP5 = N3.frac (445136050324085600212272430294621079247199224147197699644958953724499340988838945955685765539210647939201) (2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649) := rfl
  have hBridge2 : q11EdgeS004G024082F03LogP4 = N3.frac (523352393127933090271215500722290260597838720317072724427691071080864264626272156161) (491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681) := rfl
  have hBridge3 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt4 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge8 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge10 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge9.trans hBridge8
  have hInt11 : (491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (523352393127933090271215500722290260597838720317072724427691071080864264626272156161 : Int) * (850547463179885440641 : Int) * (2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649 : Int) = (445136050324085600212272430294621079247199224147197699644958953724499340988838945955685765539210647939201 : Int) * 491419385345147118607129665763334667704294124767989585162943373505884953272282622786768868919687681 * 4708288551491186023820929 := rfl
  have hBridge15 : (q11EdgeS004G024082F03LogP4 * (q11EdgeS004G024082F03LogY ^ 2)) = N3.frac (445136050324085600212272430294621079247199224147197699644958953724499340988838945955685765539210647939201) (2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (445136050324085600212272430294621079247199224147197699644958953724499340988838945955685765539210647939201 : Int) * 2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649 = (445136050324085600212272430294621079247199224147197699644958953724499340988838945955685765539210647939201 : Int) * 2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649 := rfl
  have hBridge19 : (q11EdgeS004G024082F03LogP4 * (q11EdgeS004G024082F03LogY ^ 2)) = q11EdgeS004G024082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 4 q11EdgeS004G024082F03LogP4 q11EdgeS004G024082F03LogP5 q11EdgeS004G024082F03LogP4_exact hBridge19
theorem q11EdgeS004G024082F03LogP6_exact : (q11EdgeS004G024082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F03LogP6 := by
  have hBridge1 : q11EdgeS004G024082F03LogP6 = N3.frac (378609338373064829613123066101521890759511120246476754993287824475482326068318768869094044760808962420625909164925290462467841) (10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921) := rfl
  have hBridge2 : q11EdgeS004G024082F03LogP5 = N3.frac (445136050324085600212272430294621079247199224147197699644958953724499340988838945955685765539210647939201) (2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649) := rfl
  have hBridge3 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hInt4 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge8 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge10 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge9.trans hBridge8
  have hInt11 : (2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (445136050324085600212272430294621079247199224147197699644958953724499340988838945955685765539210647939201 : Int) * (850547463179885440641 : Int) * (10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921 : Int) = (378609338373064829613123066101521890759511120246476754993287824475482326068318768869094044760808962420625909164925290462467841 : Int) * 2313744266001391695864795392416516890436161445214818231700798828532341741379847396465361546241289125934629310225852951275649 * 4708288551491186023820929 := rfl
  have hBridge15 : (q11EdgeS004G024082F03LogP5 * (q11EdgeS004G024082F03LogY ^ 2)) = N3.frac (378609338373064829613123066101521890759511120246476754993287824475482326068318768869094044760808962420625909164925290462467841) (10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (378609338373064829613123066101521890759511120246476754993287824475482326068318768869094044760808962420625909164925290462467841 : Int) * 10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921 = (378609338373064829613123066101521890759511120246476754993287824475482326068318768869094044760808962420625909164925290462467841 : Int) * 10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921 := rfl
  have hBridge19 : (q11EdgeS004G024082F03LogP5 * (q11EdgeS004G024082F03LogY ^ 2)) = q11EdgeS004G024082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03LogY ^ 2) 5 q11EdgeS004G024082F03LogP5 q11EdgeS004G024082F03LogP6 q11EdgeS004G024082F03LogP5_exact hBridge19
def q11EdgeS004G024082F03LogPositive : QI := ⟨((3781059014289 : Rat) / 1099511627776), ((3781059014291 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082F03LogPositive_exact : logPos q11EdgeS004G024082F03LogArgument q11EdgeS004G024082F03LogK = q11EdgeS004G024082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082F03LogArgument q11EdgeS004G024082F03LogK q11EdgeS004G024082F03LogDown q11EdgeS004G024082F03LogUp q11EdgeS004G024082F03LogY q11EdgeS004G024082F03LogH0 q11EdgeS004G024082F03LogP6 q11EdgeS004G024082F03LogPositive
    q11EdgeS004G024082F03LogDown_exact q11EdgeS004G024082F03LogUp_exact q11EdgeS004G024082F03LogY_exact q11EdgeS004G024082F03LogH0_exact q11EdgeS004G024082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F03LogDown = N3.frac (1070347480897) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082F03LogUp = N3.frac (535173740449) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082F03LogY = N3.frac (-29164146879) (2169859108673) := rfl
  have hBridge7 : q11EdgeS004G024082F03LogH0 = N3.frac (127263598345137670070089129003141829349049097345563407307333809374003216273673555436093846851693396462670325036563505810355604) (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695) := rfl
  have hBridge8 : q11EdgeS004G024082F03LogP6 = N3.frac (378609338373064829613123066101521890759511120246476754993287824475482326068318768869094044760808962420625909164925290462467841) (10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1070347480897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070347480896 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2169859108673 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2169859108672 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29164146879 : Int) * 1 < (0 : Int) * 2169859108673 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29164146878 rfl
  have hBridge16 : q11EdgeS004G024082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082F03LogY) = N3.frac (29164146879) (2169859108673) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29164146879) (2169859108673))
  have hInt18 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29164146879 : Int) * (127263598345137670070089129003141829349049097345563407307333809374003216273673555436093846851693396462670325036563505810355604 : Int) * (276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 : Int) = (-3711534274487656345399921582868807163604420833968380229718785110466016843623818631636389847610917944311696399921009128864380754276759916 : Int) * 2169859108673 * 127255934630076543272563746582908428973988879486815002743543935569278795775891606805594885043270901926404612062421912320160695 := rfl
  have hBridge22 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0) = N3.frac (-3711534274487656345399921582868807163604420833968380229718785110466016843623818631636389847610917944311696399921009128864380754276759916) (276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3711534274487656345399921582868807163604420833968380229718785110466016843623818631636389847610917944311696399921009128864380754276759916 : Int) * (276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 : Int) = (-7423068548975312690799843165737614327208841667936760459437570220932033687247637263272779695221835888623392799842018257728761508553519832 : Int) * 1 * 276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) = N3.frac (-7423068548975312690799843165737614327208841667936760459437570220932033687247637263272779695221835888623392799842018257728761508553519832) (276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23637958297457448230498000981096335869956353350036138219448424517133653571824006742613862932449091090165213230098514472474176729287547549381849944190093230048833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29164146879 : Int) * (378609338373064829613123066101521890759511120246476754993287824475482326068318768869094044760808962420625909164925290462467841 : Int) * (23637958297457448230498000981096335869956353350036138219448424517133653571824006742613862932449091090165213230098514472474176729287547549381849944190093230048833 : Int) = (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239 : Int) * 2169859108673 * 10893775638692729917862387656173549576543084236519306085872802908888800172799903387238508184669460613607114548720702644434158279728897046491694257921 := rfl
  have hBridge32 : ((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) = N3.frac (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239) (23637958297457448230498000981096335869956353350036138219448424517133653571824006742613862932449091090165213230098514472474176729287547549381849944190093230048833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2169859108673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29164146879 : Int) * (-29164146879 : Int) * (4708288551491186023820929 : Int) = (850547463179885440641 : Int) * 2169859108673 * 2169859108673 := rfl
  have hBridge37 : (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) = N3.frac (850547463179885440641) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082F03LogY ^ 2) = (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogY) := pow_two q11EdgeS004G024082F03LogY
  have hBridge39 : (q11EdgeS004G024082F03LogY ^ 2) = N3.frac (850547463179885440641) (4708288551491186023820929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4708288551491186023820929 - (850547463179885440641 : Int) * 1) * (4708288551491186023820929 : Int) = (4707438004028006138380288 : Int) * 1 * 4708288551491186023820929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2)) = N3.frac (4707438004028006138380288) (4708288551491186023820929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23637958297457448230498000981096335869956353350036138219448424517133653571824006742613862932449091090165213230098514472474176729287547549381849944190093230048833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4708288551491186023820929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23633688124708947772817846534351577516013889814484854702665705727679676993188973130834292446830141845513199693083753520004116203661454089459113902538823907147776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4707438004028006138380288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239 : Int) * 4708288551491186023820929 * (23633688124708947772817846534351577516013889814484854702665705727679676993188973130834292446830141845513199693083753520004116203661454089459113902538823907147776 : Int) = (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239 : Int) * 23637958297457448230498000981096335869956353350036138219448424517133653571824006742613862932449091090165213230098514472474176729287547549381849944190093230048833 * (4707438004028006138380288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))) = N3.frac (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239) (23633688124708947772817846534351577516013889814484854702665705727679676993188973130834292446830141845513199693083753520004116203661454089459113902538823907147776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23633688124708947772817846534351577516013889814484854702665705727679676993188973130834292446830141845513199693083753520004116203661454089459113902538823907147776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11816844062354473886408923267175788758006944907242427351332852863839838496594486565417146223415070922756599846541876760002058101830727044729556951269411953573888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239 : Int) * (11816844062354473886408923267175788758006944907242427351332852863839838496594486565417146223415070922756599846541876760002058101830727044729556951269411953573888 : Int) = (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239 : Int) * 1 * 23633688124708947772817846534351577516013889814484854702665705727679676993188973130834292446830141845513199693083753520004116203661454089459113902538823907147776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2)))) = N3.frac (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239) (11816844062354473886408923267175788758006944907242427351332852863839838496594486565417146223415070922756599846541876760002058101830727044729556951269411953573888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G024082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G024082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G024082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((535173740449 : Int) * 1099511627776 - (1070347480897 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G024082F03LogUp - q11EdgeS004G024082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1070347480897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1070347480897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1070347480897 : Int) = (1 : Int) * 1099511627776 * (1070347480897 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082F03LogUp - q11EdgeS004G024082F03LogDown) / q11EdgeS004G024082F03LogDown) = N3.frac (1) (1070347480897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11816844062354473886408923267175788758006944907242427351332852863839838496594486565417146223415070922756599846541876760002058101830727044729556951269411953573888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7423068548975312690799843165737614327208841667936760459437570220932033687247637263272779695221835888623392799842018257728761508553519832 : Int) * 11816844062354473886408923267175788758006944907242427351332852863839838496594486565417146223415070922756599846541876760002058101830727044729556951269411953573888 - (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239 : Int) * 276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735) * (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 : Int) = (-17471817496975706851722431866908139932464696327098946972188565725809949832306311365142638869689048752114179004450950182658975905800671446485980323930110473938953 : Int) * 276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 * 11816844062354473886408923267175788758006944907242427351332852863839838496594486565417146223415070922756599846541876760002058101830727044729556951269411953573888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))))) = N3.frac (-17471817496975706851722431866908139932464696327098946972188565725809949832306311365142638869689048752114179004450950182658975905800671446485980323930110473938953) (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17471817496975706851722431866908139932464696327098946972188565725809949832306311365142638869689048752114179004450950182658975905800671446485980323930110473938953 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840) * (12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 : Int) = (42629270980088161116247944569611647563736879736259704156343518465205473420228098626234467432420061739364458003489316456787320568155708275716519034430155030967427204695463517403 : Int) * 649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))))) + ((q11EdgeS004G024082F03LogK : Rat) * L2.lo)) = N3.frac (42629270980088161116247944569611647563736879736259704156343518465205473420228098626234467432420061739364458003489316456787320568155708275716519034430155030967427204695463517403) (12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11816844062354473886408923267175788758006944907242427351332852863839838496594486565417146223415070922756599846541876760002058101830727044729556951269411953573888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7423068548975312690799843165737614327208841667936760459437570220932033687247637263272779695221835888623392799842018257728761508553519832 : Int) * 11816844062354473886408923267175788758006944907242427351332852863839838496594486565417146223415070922756599846541876760002058101830727044729556951269411953573888 + (11041818354073073588226229845687610347544175177102078764883542772125337691825019163890711445068433002894725393998793406109149951738018239 : Int) * 276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735) * (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 : Int) = (-17471817496975706851721217266889191894369991441815921335050335866540468603642174175437705082542948000006151026191992655028657486007331579211308317435419291932663 : Int) * 276127448889767442163170085655963133189478237944674415508750293639569828643714959405049898049519698290505110173323154904688043060828207735 * 11816844062354473886408923267175788758006944907242427351332852863839838496594486565417146223415070922756599846541876760002058101830727044729556951269411953573888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))))) = N3.frac (-17471817496975706851721217266889191894369991441815921335050335866540468603642174175437705082542948000006151026191992655028657486007331579211308317435419291932663) (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1070347480897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17471817496975706851721217266889191894369991441815921335050335866540468603642174175437705082542948000006151026191992655028657486007331579211308317435419291932663 : Int) * 1070347480897 + (1 : Int) * 649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840) * (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 : Int) = (-17471817496368496170116372378243361743418116695227504718972981436087733774579851371964768231808531652168290524347253298604823966926280882492717909296606243837943 : Int) * 649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 * 1070347480897 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))))) + ((q11EdgeS004G024082F03LogUp - q11EdgeS004G024082F03LogDown) / q11EdgeS004G024082F03LogDown)) = N3.frac (-17471817496368496170116372378243361743418116695227504718972981436087733774579851371964768231808531652168290524347253298604823966926280882492717909296606243837943) (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17471817496368496170116372378243361743418116695227504718972981436087733774579851371964768231808531652168290524347253298604823966926280882492717909296606243837943 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840) * (12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 : Int) = (42629270980099742740943831021443699003171103550849105099368487454371997994113882671086415717035463978313959111497564621685472288139255613687134962939618420696004592726451987237 : Int) * 649926423429496063752490779694668381690381969898333504323306907511191117312696761097943042287828900751612991559803221800113195600689987460125632319817657446563840 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))))) + ((q11EdgeS004G024082F03LogUp - q11EdgeS004G024082F03LogDown) / q11EdgeS004G024082F03LogDown)) + ((q11EdgeS004G024082F03LogK : Rat) * L2.hi)) = N3.frac (42629270980099742740943831021443699003171103550849105099368487454371997994113882671086415717035463978313959111497564621685472288139255613687134962939618420696004592726451987237) (12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3781059014289 : Int) * 12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 ≤ (42629270980088161116247944569611647563736879736259704156343518465205473420228098626234467432420061739364458003489316456787320568155708275716519034430155030967427204695463517403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2029911127080991824593811155795793832144918577366594148996312369108860879274476260388403606339618602791357327298228020953320185796152545103154415204563514294642382595034185728 rfl
  have hInt115 : (42629270980088161116247944569611647563736879736259704156343518465205473420228098626234467432420061739364458003489316456787320568155708275716519034430155030967427204695463517403 : Int) * 1099511627776 < ((3781059014289 : Int)+1) * 12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10366451624488681022247825114625584907982301002298275241935902511094216767223188402887182374797254656783780603758809748366465802071011827534129526442349202505357617404965814271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))))) + ((q11EdgeS004G024082F03LogK : Rat) * L2.lo))) = N3.frac (3781059014289) 1099511627776 := root129_rdn_cert (3781059014289 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3781059014291 : Int)-1) * 12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 < (42629270980099742740943831021443699003171103550849105099368487454371997994113882671086415717035463978313959111497564621685472288139255613687134962939618420696004592726451987237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2367679397176152602876070427061717954313946939794811448470841250768979893951862939564671493563616872480748417572853144557815708752520185219607534304453536233154380063846694911 rfl
  have hInt119 : (42629270980099742740943831021443699003171103550849105099368487454371997994113882671086415717035463978313959111497564621685472288139255613687134962939618420696004592726451987237 : Int) * 1099511627776 ≤ (3781059014291 : Int) * 12396362751569672846841636270421378740127219579664869390932214880203077646497664663275585981136873259575137931057037769319785987867164372637283941646912716800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10028683354393520243965565843359660785813272639870057942461373629434097752545801723710914487573256387094389513484184624761970279114644187417676407342459180566845619936153305088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))))) + ((q11EdgeS004G024082F03LogUp - q11EdgeS004G024082F03LogDown) / q11EdgeS004G024082F03LogDown)) + ((q11EdgeS004G024082F03LogK : Rat) * L2.hi))) = N3.frac (3781059014291) 1099511627776 := root129_rup_cert (3781059014291 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082F03LogPositive.lo = N3.frac (3781059014289) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G024082F03LogPositive.hi = N3.frac (3781059014291) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3781059014289 : Int) * 1099511627776 = (3781059014289 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))))) + ((q11EdgeS004G024082F03LogK : Rat) * L2.lo))) = q11EdgeS004G024082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3781059014291 : Int) * 1099511627776 = (3781059014291 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082F03LogY * q11EdgeS004G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F03LogY) * q11EdgeS004G024082F03LogP6) / ((1 : Rat) - (q11EdgeS004G024082F03LogY ^ 2))))) + ((q11EdgeS004G024082F03LogUp - q11EdgeS004G024082F03LogDown) / q11EdgeS004G024082F03LogDown)) + ((q11EdgeS004G024082F03LogK : Rat) * L2.hi))) = q11EdgeS004G024082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082F03LogValue : QI := ⟨((3781059014289 : Rat) / 1099511627776), ((3781059014291 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082F03LogValue_exact : logI q11EdgeS004G024082F03LogArgument = q11EdgeS004G024082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082F03LogArgument q11EdgeS004G024082F03LogK q11EdgeS004G024082F03LogPositive q11EdgeS004G024082F03LogValue q11EdgeS004G024082F03LogK_exact q11EdgeS004G024082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F03LogArgument = N3.frac (1079958649227833151856849958003057068309896601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (1079958649227833151856849958003057068309896601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1079958649227833151856849958003057068309896600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F03LogPositive.lo = N3.frac (3781059014289) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082F03LogPositive.hi = N3.frac (3781059014291) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G024082F03LogValue.lo = N3.frac (3781059014289) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082F03LogValue.hi = N3.frac (3781059014291) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3781059014289 : Int) * 1099511627776 = (3781059014289 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082F03LogPositive.lo = q11EdgeS004G024082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3781059014291 : Int) * 1099511627776 = (3781059014291 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G024082F03LogPositive.hi = q11EdgeS004G024082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082F03AtanMagnitude : Rat := ((1413328033473046930563 : Rat) / 209794193650000000000)
def q11EdgeS004G024082F03AtanReduced : Rat := ((209794193650000000000 : Rat) / 1413328033473046930563)
def q11EdgeS004G024082F03AtanRatio : Rat := ((-574151258873046930563 : Rat) / 5863106327542187722252)
def q11EdgeS004G024082F03AtanDown : Rat := ((-53835454277 : Rat) / 549755813888)
def q11EdgeS004G024082F03AtanUp : Rat := ((-107670908553 : Rat) / 1099511627776)
def q11EdgeS004G024082F03AtanIndex : Nat := 1
theorem q11EdgeS004G024082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082F03AtanArgument = q11EdgeS004G024082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082F03AtanArgument = N3.frac (1413328033473046930563) (209794193650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (209794193650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209794193649999999999 rfl
  have hInt5 : (0 : Int) * 209794193650000000000 ≤ (1413328033473046930563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1413328033473046930563 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082F03AtanMagnitude = N3.frac (1413328033473046930563) (209794193650000000000) := rfl
  have hInt8 : (209794193650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (209794193650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1413328033473046930563 : Int) * 209794193650000000000 = (1413328033473046930563 : Int) * 209794193650000000000 := rfl
  have hBridge11 : q11EdgeS004G024082F03AtanArgument = q11EdgeS004G024082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082F03AtanMagnitude = q11EdgeS004G024082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G024082F03AtanMagnitude = N3.frac (1413328033473046930563) (209794193650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (209794193650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209794193649999999999 rfl
  have hInt5 : (1 : Int) * 209794193650000000000 < (1413328033473046930563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203533839823046930562 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (209794193650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 209794193650000000000 * (1413328033473046930563 : Int) = (209794193650000000000 : Int) * 1 * (1413328033473046930563 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082F03AtanMagnitude) = N3.frac (209794193650000000000) (1413328033473046930563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082F03AtanReduced = N3.frac (209794193650000000000) (1413328033473046930563) := rfl
  have hInt14 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (209794193650000000000 : Int) * 1413328033473046930563 = (209794193650000000000 : Int) * 1413328033473046930563 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082F03AtanMagnitude) = q11EdgeS004G024082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082F03AtanIndex_exact : atIdx q11EdgeS004G024082F03AtanReduced = q11EdgeS004G024082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G024082F03AtanReduced = N3.frac (209794193650000000000) (1413328033473046930563) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1413328033473046930563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1413328033473046930562 rfl
  have hInt12 : (1 : Int) * 1413328033473046930563 ≤ (209794193650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265025515726953069437 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1413328033473046930563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1413328033473046930562 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (209794193650000000000 : Int) * 8 < (3 : Int) * 1413328033473046930563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2561630551219140791688 rfl
  have hBridge25 : q11EdgeS004G024082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G024082F03AtanIndex]
theorem q11EdgeS004G024082F03AtanRatio_exact : (q11EdgeS004G024082F03AtanReduced - (q11EdgeS004G024082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082F03AtanReduced * ((q11EdgeS004G024082F03AtanIndex : Rat) / 4)) = q11EdgeS004G024082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G024082F03AtanReduced = N3.frac (209794193650000000000) (1413328033473046930563) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G024082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G024082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5653312133892187722252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((209794193650000000000 : Int) * 4 - (1 : Int) * 1413328033473046930563) * (5653312133892187722252 : Int) = (-574151258873046930563 : Int) * 1413328033473046930563 * 4 := rfl
  have hBridge16 : (q11EdgeS004G024082F03AtanReduced - ((q11EdgeS004G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-574151258873046930563) (5653312133892187722252) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209794193650000000000 : Int) * (1 : Int) * (1413328033473046930563 : Int) = (52448548412500000000 : Int) * 1413328033473046930563 * 4 := rfl
  have hBridge22 : (q11EdgeS004G024082F03AtanReduced * ((q11EdgeS004G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (52448548412500000000) (1413328033473046930563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1413328033473046930563 + (52448548412500000000 : Int) * 1) * (1413328033473046930563 : Int) = (1465776581885546930563 : Int) * 1 * 1413328033473046930563 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082F03AtanReduced * ((q11EdgeS004G024082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1465776581885546930563) (1413328033473046930563) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5653312133892187722252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1413328033473046930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5863106327542187722252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1465776581885546930563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-574151258873046930563 : Int) * 1413328033473046930563 * (5863106327542187722252 : Int) = (-574151258873046930563 : Int) * 5653312133892187722252 * (1465776581885546930563 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082F03AtanReduced - ((q11EdgeS004G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F03AtanReduced * ((q11EdgeS004G024082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-574151258873046930563) (5863106327542187722252) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082F03AtanRatio = N3.frac (-574151258873046930563) (5863106327542187722252) := rfl
  have hInt35 : (5863106327542187722252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5863106327542187722252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-574151258873046930563 : Int) * 5863106327542187722252 = (-574151258873046930563 : Int) * 5863106327542187722252 := rfl
  have hBridge38 : ((q11EdgeS004G024082F03AtanReduced - ((q11EdgeS004G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F03AtanReduced * ((q11EdgeS004G024082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082F03AtanDown_exact : rdn q11EdgeS004G024082F03AtanRatio = q11EdgeS004G024082F03AtanDown := by
  have hBridge1 : q11EdgeS004G024082F03AtanRatio = N3.frac (-574151258873046930563) (5863106327542187722252) := rfl
  have hInt2 : 0 < (5863106327542187722252 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-107670908554 : Int) * 5863106327542187722252 ≤ (-574151258873046930563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030271863532068825720 rfl
  have hInt4 : (-574151258873046930563 : Int) * 1099511627776 < ((-107670908554 : Int)+1) * 5863106327542187722252 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3832834464010118896531 rfl
  have hBridge5 : (rdn q11EdgeS004G024082F03AtanRatio) = N3.frac (-107670908554) 1099511627776 := root129_rdn_cert (-107670908554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107670908554 : Int) * 549755813888 = (-53835454277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082F03AtanRatio) = q11EdgeS004G024082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082F03AtanUp_exact : rup q11EdgeS004G024082F03AtanRatio = q11EdgeS004G024082F03AtanUp := by
  have hBridge1 : q11EdgeS004G024082F03AtanRatio = N3.frac (-574151258873046930563) (5863106327542187722252) := rfl
  have hInt2 : 0 < (5863106327542187722252 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-107670908553 : Int)-1) * 5863106327542187722252 < (-574151258873046930563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2030271863532068825719 rfl
  have hInt4 : (-574151258873046930563 : Int) * 1099511627776 ≤ (-107670908553 : Int) * 5863106327542187722252 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3832834464010118896532 rfl
  have hBridge5 : (rup q11EdgeS004G024082F03AtanRatio) = N3.frac (-107670908553) 1099511627776 := root129_rup_cert (-107670908553 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F03AtanUp = N3.frac (-107670908553) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107670908553 : Int) * 1099511627776 = (-107670908553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082F03AtanRatio) = q11EdgeS004G024082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082F03AtanH0 : Rat := ((791819826336397291903965281431524752589027878939762637268467853610621213374741146394972732182406630389421963952108967287 : Rat) / (315 * 2 ^ 390))
def q11EdgeS004G024082F03AtanH1 : Rat := ((871081941482540425354857659309154853343232247166977100382977917514498799867596152825414646138737 : Rat) / (315 * 2 ^ 312))
def q11EdgeS004G024082F03AtanH2 : Rat := ((1727415032479905108738708497779897648718815265983868337131913831149726567 : Rat) / (315 * 2 ^ 234))
def q11EdgeS004G024082F03AtanH3 : Rat := ((816011170268505977410159364815573781808605501645 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G024082F03AtanH4 : Rat := ((299860154427757419282493 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G024082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F03AtanP1 : Rat := ((2898256137210957592729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G024082F03AtanP2 : Rat := ((8399888636880981044591644761676014633667441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G024082F03AtanP3 : Rat := ((24345028793728888137096498057502345001478362657872477150105636489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G024082F03AtanP4 : Rat := ((70558129112002225826769659789232352846212657965674859596171155152785726454773783488481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G024082F03AtanP5 : Rat := ((204495530728983584425025029351249952350996019827380851040463806816263736300050211993449895912886399660854649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G024082F03AtanP6 : Rat := ((592680426967488642218512031175126320799744051062422306572551681888186384799780499734005010595498539558564835891728611767808247121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G024082F03AtanH6_exact : hsum (-q11EdgeS004G024082F03AtanDown ^ 2) 6 0 = q11EdgeS004G024082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge8 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (-2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082F03AtanH5_exact : hsum (-q11EdgeS004G024082F03AtanDown ^ 2) 5 1 = q11EdgeS004G024082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge8 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (-2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2898256137210957592729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH6)) = q11EdgeS004G024082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F03AtanDown ^ 2) 5 0 q11EdgeS004G024082F03AtanH6 q11EdgeS004G024082F03AtanH5 q11EdgeS004G024082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9af043f687c64c2c : q11EdgeS004G024082F03AtanH4 = N3.frac (299860154427757419282493) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanH4_exact : hsum (-q11EdgeS004G024082F03AtanDown ^ 2) 4 2 = q11EdgeS004G024082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge8 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (-2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F03AtanH4 = N3.frac (299860154427757419282493) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9af043f687c64c2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2898256137210957592729 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-263477830655541599339 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH5) = N3.frac (-263477830655541599339) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-263477830655541599339 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299860154427757419282493 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH5)) = N3.frac (299860154427757419282493) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299860154427757419282493 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299860154427757419282493 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH5)) = q11EdgeS004G024082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F03AtanDown ^ 2) 4 1 q11EdgeS004G024082F03AtanH5 q11EdgeS004G024082F03AtanH4 q11EdgeS004G024082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42d09709555e8fee : q11EdgeS004G024082F03AtanH3 = N3.frac (816011170268505977410159364815573781808605501645) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanH3_exact : hsum (-q11EdgeS004G024082F03AtanDown ^ 2) 3 3 = q11EdgeS004G024082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge8 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (-2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F03AtanH3 = N3.frac (816011170268505977410159364815573781808605501645) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_42d09709555e8fee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F03AtanH4 = N3.frac (299860154427757419282493) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9af043f687c64c2c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2898256137210957592729 : Int) * (299860154427757419282493 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-869071532875273439916193369619345249693793397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH4) = N3.frac (-869071532875273439916193369619345249693793397) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-869071532875273439916193369619345249693793397 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (816011170268505977410159364815573781808605501645 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH4)) = N3.frac (816011170268505977410159364815573781808605501645) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (816011170268505977410159364815573781808605501645 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (816011170268505977410159364815573781808605501645 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH4)) = q11EdgeS004G024082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F03AtanDown ^ 2) 3 2 q11EdgeS004G024082F03AtanH4 q11EdgeS004G024082F03AtanH3 q11EdgeS004G024082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_816388149c7584a4 : q11EdgeS004G024082F03AtanH2 = N3.frac (1727415032479905108738708497779897648718815265983868337131913831149726567) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanH2_exact : hsum (-q11EdgeS004G024082F03AtanDown ^ 2) 2 4 = q11EdgeS004G024082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge8 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (-2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F03AtanH2 = N3.frac (1727415032479905108738708497779897648718815265983868337131913831149726567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_816388149c7584a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F03AtanH3 = N3.frac (816011170268505977410159364815573781808605501645) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_42d09709555e8fee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2898256137210957592729 : Int) * (816011170268505977410159364815573781808605501645 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-2365009382263393138969995902782553059772839000613814953808454649539205 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH3) = N3.frac (-2365009382263393138969995902782553059772839000613814953808454649539205) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-2365009382263393138969995902782553059772839000613814953808454649539205 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1727415032479905108738708497779897648718815265983868337131913831149726567 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH3)) = N3.frac (1727415032479905108738708497779897648718815265983868337131913831149726567) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1727415032479905108738708497779897648718815265983868337131913831149726567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1727415032479905108738708497779897648718815265983868337131913831149726567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH3)) = q11EdgeS004G024082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F03AtanDown ^ 2) 2 3 q11EdgeS004G024082F03AtanH3 q11EdgeS004G024082F03AtanH2 q11EdgeS004G024082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_159a9c61e69c405e : q11EdgeS004G024082F03AtanH1 = N3.frac (871081941482540425354857659309154853343232247166977100382977917514498799867596152825414646138737) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanH1_exact : hsum (-q11EdgeS004G024082F03AtanDown ^ 2) 1 5 = q11EdgeS004G024082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge8 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (-2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F03AtanH1 = N3.frac (871081941482540425354857659309154853343232247166977100382977917514498799867596152825414646138737) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_159a9c61e69c405e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F03AtanH2 = N3.frac (1727415032479905108738708497779897648718815265983868337131913831149726567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_816388149c7584a4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2898256137210957592729 : Int) * (1727415032479905108738708497779897648718815265983868337131913831149726567 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-5006491219395350627475462361950506161783279580868762290613366943833509534619697769940897331343 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH2) = N3.frac (-5006491219395350627475462361950506161783279580868762290613366943833509534619697769940897331343) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-5006491219395350627475462361950506161783279580868762290613366943833509534619697769940897331343 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (871081941482540425354857659309154853343232247166977100382977917514498799867596152825414646138737 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH2)) = N3.frac (871081941482540425354857659309154853343232247166977100382977917514498799867596152825414646138737) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (871081941482540425354857659309154853343232247166977100382977917514498799867596152825414646138737 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (871081941482540425354857659309154853343232247166977100382977917514498799867596152825414646138737 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH2)) = q11EdgeS004G024082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F03AtanDown ^ 2) 1 4 q11EdgeS004G024082F03AtanH2 q11EdgeS004G024082F03AtanH1 q11EdgeS004G024082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2d44d182d4ce450 : q11EdgeS004G024082F03AtanH0 = N3.frac (791819826336397291903965281431524752589027878939762637268467853610621213374741146394972732182406630389421963952108967287) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanH0_exact : hsum (-q11EdgeS004G024082F03AtanDown ^ 2) 0 6 = q11EdgeS004G024082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge8 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (-2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F03AtanH0 = N3.frac (791819826336397291903965281431524752589027878939762637268467853610621213374741146394972732182406630389421963952108967287) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f2d44d182d4ce450
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F03AtanH1 = N3.frac (871081941482540425354857659309154853343232247166977100382977917514498799867596152825414646138737) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_159a9c61e69c405e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2898256137210957592729 : Int) * (871081941482540425354857659309154853343232247166977100382977917514498799867596152825414646138737 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-2524618582915409015580166987370501721379664752820767557369741418972537538642619531138875516073268929239656332476443273 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH1) = N3.frac (-2524618582915409015580166987370501721379664752820767557369741418972537538642619531138875516073268929239656332476443273) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-2524618582915409015580166987370501721379664752820767557369741418972537538642619531138875516073268929239656332476443273 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (791819826336397291903965281431524752589027878939762637268467853610621213374741146394972732182406630389421963952108967287 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH1)) = N3.frac (791819826336397291903965281431524752589027878939762637268467853610621213374741146394972732182406630389421963952108967287) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (791819826336397291903965281431524752589027878939762637268467853610621213374741146394972732182406630389421963952108967287 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (791819826336397291903965281431524752589027878939762637268467853610621213374741146394972732182406630389421963952108967287 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F03AtanDown ^ 2)) * q11EdgeS004G024082F03AtanH1)) = q11EdgeS004G024082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F03AtanDown ^ 2) 0 5 q11EdgeS004G024082F03AtanH1 q11EdgeS004G024082F03AtanH0 q11EdgeS004G024082F03AtanH1_exact hBridge33
theorem q11EdgeS004G024082F03AtanP0_exact : (q11EdgeS004G024082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3fbca0ec521b39b7 : q11EdgeS004G024082F03AtanP1 = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanP1_exact : (q11EdgeS004G024082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G024082F03AtanP1 = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3fbca0ec521b39b7
  have hBridge2 : q11EdgeS004G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge10 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2898256137210957592729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F03AtanP0 * (q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2898256137210957592729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2898256137210957592729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F03AtanP0 * (q11EdgeS004G024082F03AtanDown ^ 2)) = q11EdgeS004G024082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03AtanDown ^ 2) 0 q11EdgeS004G024082F03AtanP0 q11EdgeS004G024082F03AtanP1 q11EdgeS004G024082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb69ca42bb285b9a : q11EdgeS004G024082F03AtanP2 = N3.frac (8399888636880981044591644761676014633667441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanP2_exact : (q11EdgeS004G024082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G024082F03AtanP2 = N3.frac (8399888636880981044591644761676014633667441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cb69ca42bb285b9a
  have hBridge2 : q11EdgeS004G024082F03AtanP1 = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3fbca0ec521b39b7
  have hBridge3 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge10 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2898256137210957592729 : Int) * (2898256137210957592729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8399888636880981044591644761676014633667441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F03AtanP1 * (q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (8399888636880981044591644761676014633667441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8399888636880981044591644761676014633667441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8399888636880981044591644761676014633667441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F03AtanP1 * (q11EdgeS004G024082F03AtanDown ^ 2)) = q11EdgeS004G024082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03AtanDown ^ 2) 1 q11EdgeS004G024082F03AtanP1 q11EdgeS004G024082F03AtanP2 q11EdgeS004G024082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a84c93bf6b84430c : q11EdgeS004G024082F03AtanP3 = N3.frac (24345028793728888137096498057502345001478362657872477150105636489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanP3_exact : (q11EdgeS004G024082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G024082F03AtanP3 = N3.frac (24345028793728888137096498057502345001478362657872477150105636489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a84c93bf6b84430c
  have hBridge2 : q11EdgeS004G024082F03AtanP2 = N3.frac (8399888636880981044591644761676014633667441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cb69ca42bb285b9a
  have hBridge3 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge10 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8399888636880981044591644761676014633667441 : Int) * (2898256137210957592729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (24345028793728888137096498057502345001478362657872477150105636489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F03AtanP2 * (q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (24345028793728888137096498057502345001478362657872477150105636489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24345028793728888137096498057502345001478362657872477150105636489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (24345028793728888137096498057502345001478362657872477150105636489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F03AtanP2 * (q11EdgeS004G024082F03AtanDown ^ 2)) = q11EdgeS004G024082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03AtanDown ^ 2) 2 q11EdgeS004G024082F03AtanP2 q11EdgeS004G024082F03AtanP3 q11EdgeS004G024082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c43f03b0cc60ff7e : q11EdgeS004G024082F03AtanP4 = N3.frac (70558129112002225826769659789232352846212657965674859596171155152785726454773783488481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanP4_exact : (q11EdgeS004G024082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G024082F03AtanP4 = N3.frac (70558129112002225826769659789232352846212657965674859596171155152785726454773783488481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c43f03b0cc60ff7e
  have hBridge2 : q11EdgeS004G024082F03AtanP3 = N3.frac (24345028793728888137096498057502345001478362657872477150105636489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a84c93bf6b84430c
  have hBridge3 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge10 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24345028793728888137096498057502345001478362657872477150105636489 : Int) * (2898256137210957592729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (70558129112002225826769659789232352846212657965674859596171155152785726454773783488481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F03AtanP3 * (q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (70558129112002225826769659789232352846212657965674859596171155152785726454773783488481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70558129112002225826769659789232352846212657965674859596171155152785726454773783488481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (70558129112002225826769659789232352846212657965674859596171155152785726454773783488481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F03AtanP3 * (q11EdgeS004G024082F03AtanDown ^ 2)) = q11EdgeS004G024082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03AtanDown ^ 2) 3 q11EdgeS004G024082F03AtanP3 q11EdgeS004G024082F03AtanP4 q11EdgeS004G024082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e5fe575f284b612 : q11EdgeS004G024082F03AtanP5 = N3.frac (204495530728983584425025029351249952350996019827380851040463806816263736300050211993449895912886399660854649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanP5_exact : (q11EdgeS004G024082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G024082F03AtanP5 = N3.frac (204495530728983584425025029351249952350996019827380851040463806816263736300050211993449895912886399660854649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4e5fe575f284b612
  have hBridge2 : q11EdgeS004G024082F03AtanP4 = N3.frac (70558129112002225826769659789232352846212657965674859596171155152785726454773783488481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c43f03b0cc60ff7e
  have hBridge3 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge10 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70558129112002225826769659789232352846212657965674859596171155152785726454773783488481 : Int) * (2898256137210957592729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (204495530728983584425025029351249952350996019827380851040463806816263736300050211993449895912886399660854649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F03AtanP4 * (q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (204495530728983584425025029351249952350996019827380851040463806816263736300050211993449895912886399660854649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204495530728983584425025029351249952350996019827380851040463806816263736300050211993449895912886399660854649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (204495530728983584425025029351249952350996019827380851040463806816263736300050211993449895912886399660854649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F03AtanP4 * (q11EdgeS004G024082F03AtanDown ^ 2)) = q11EdgeS004G024082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03AtanDown ^ 2) 4 q11EdgeS004G024082F03AtanP4 q11EdgeS004G024082F03AtanP5 q11EdgeS004G024082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3cdb0db2193a9a7 : q11EdgeS004G024082F03AtanP6 = N3.frac (592680426967488642218512031175126320799744051062422306572551681888186384799780499734005010595498539558564835891728611767808247121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanP6_exact : (q11EdgeS004G024082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G024082F03AtanP6 = N3.frac (592680426967488642218512031175126320799744051062422306572551681888186384799780499734005010595498539558564835891728611767808247121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3cdb0db2193a9a7
  have hBridge2 : q11EdgeS004G024082F03AtanP5 = N3.frac (204495530728983584425025029351249952350996019827380851040463806816263736300050211993449895912886399660854649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4e5fe575f284b612
  have hBridge3 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53835454277 : Int) * (-53835454277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2898256137210957592729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F03AtanDown ^ 2) = (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanDown) := pow_two q11EdgeS004G024082F03AtanDown
  have hBridge10 : (q11EdgeS004G024082F03AtanDown ^ 2) = N3.frac (2898256137210957592729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204495530728983584425025029351249952350996019827380851040463806816263736300050211993449895912886399660854649 : Int) * (2898256137210957592729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (592680426967488642218512031175126320799744051062422306572551681888186384799780499734005010595498539558564835891728611767808247121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F03AtanP5 * (q11EdgeS004G024082F03AtanDown ^ 2)) = N3.frac (592680426967488642218512031175126320799744051062422306572551681888186384799780499734005010595498539558564835891728611767808247121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (592680426967488642218512031175126320799744051062422306572551681888186384799780499734005010595498539558564835891728611767808247121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (592680426967488642218512031175126320799744051062422306572551681888186384799780499734005010595498539558564835891728611767808247121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F03AtanP5 * (q11EdgeS004G024082F03AtanDown ^ 2)) = q11EdgeS004G024082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F03AtanDown ^ 2) 5 q11EdgeS004G024082F03AtanP5 q11EdgeS004G024082F03AtanP6 q11EdgeS004G024082F03AtanP5_exact hBridge19
def q11EdgeS004G024082F03AtanSeries : QI := ⟨((-167485713616482186994314614906174902287018062151138661569515488787264571898963262651967800349519335094063188306864655319091086919784974938926908474462485783 : Rat) / (4095 * 2 ^ 507)), ((-167485713614901592243360767209914422940734768150063107971496122757150420847012412930067438154766975155016737135790894577009886340972316697308599744126599913 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS004G024082F03AtanShifted : QI := ⟨((24113071455753464363185082205052951215967781858351591703133906954328573398538075413326435589256969633683124286482545586160349622968743354847855481408805743645097448346777 : Rat) / (390529632568359375 * 2 ^ 507)), ((24113071455904201625375463115767116216068444187458290916283084145092239239837320649618597642956397082758983439682776431431042267804908021525205655808951126072853315545959 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G024082F03AtanPositive : QI := ⟨((232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721 : Rat) / (390529632568359375 * 2 ^ 507)), ((232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G024082F03AtanValue : QI := ⟨((782540320951 : Rat) / 549755813888), ((97817540119 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_00e24319acaa2a7a : q11EdgeS004G024082F03AtanSeries.lo = N3.frac (-167485713616482186994314614906174902287018062151138661569515488787264571898963262651967800349519335094063188306864655319091086919784974938926908474462485783) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45b667bd4b36429a : q11EdgeS004G024082F03AtanSeries.hi = N3.frac (-167485713614901592243360767209914422940734768150063107971496122757150420847012412930067438154766975155016737135790894577009886340972316697308599744126599913) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanSeries_exact : atser q11EdgeS004G024082F03AtanRatio = q11EdgeS004G024082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082F03AtanRatio q11EdgeS004G024082F03AtanDown q11EdgeS004G024082F03AtanUp q11EdgeS004G024082F03AtanH0 q11EdgeS004G024082F03AtanP6 q11EdgeS004G024082F03AtanSeries
    q11EdgeS004G024082F03AtanDown_exact q11EdgeS004G024082F03AtanUp_exact q11EdgeS004G024082F03AtanH0_exact q11EdgeS004G024082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F03AtanDown = N3.frac (-53835454277) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082F03AtanUp = N3.frac (-107670908553) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082F03AtanH0 = N3.frac (791819826336397291903965281431524752589027878939762637268467853610621213374741146394972732182406630389421963952108967287) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f2d44d182d4ce450
  have hBridge7 : q11EdgeS004G024082F03AtanP6 = N3.frac (592680426967488642218512031175126320799744051062422306572551681888186384799780499734005010595498539558564835891728611767808247121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3cdb0db2193a9a7
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-53835454277 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53835454276 rfl
  have hBridge11 : q11EdgeS004G024082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-53835454277 : Int) * (791819826336397291903965281431524752589027878939762637268467853610621213374741146394972732182406630389421963952108967287 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (-42627980056355196829202545183502287924400347748539882695899537306898927694202137853457117906067718574151364844803304526100977236499 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanH0) = N3.frac (-42627980056355196829202545183502287924400347748539882695899537306898927694202137853457117906067718574151364844803304526100977236499) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G024082F03AtanDown) = N3.frac (53835454277) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-53835454277) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (53835454277 : Int) * (592680426967488642218512031175126320799744051062422306572551681888186384799780499734005010595498539558564835891728611767808247121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (31907220026881072563671516297302911623113854934273789358351482653510907145342510893066237410002862168425392986389164201318525028386112386517 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G024082F03AtanDown) * q11EdgeS004G024082F03AtanP6) = N3.frac (31907220026881072563671516297302911623113854934273789358351482653510907145342510893066237410002862168425392986389164201318525028386112386517) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31907220026881072563671516297302911623113854934273789358351482653510907145342510893066237410002862168425392986389164201318525028386112386517 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (31907220026881072563671516297302911623113854934273789358351482653510907145342510893066237410002862168425392986389164201318525028386112386517 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G024082F03AtanDown) * q11EdgeS004G024082F03AtanP6) / (13 : Rat)) = N3.frac (31907220026881072563671516297302911623113854934273789358351482653510907145342510893066237410002862168425392986389164201318525028386112386517) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-42627980056355196829202545183502287924400347748539882695899537306898927694202137853457117906067718574151364844803304526100977236499 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (31907220026881072563671516297302911623113854934273789358351482653510907145342510893066237410002862168425392986389164201318525028386112386517 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-167485713616482186994314614906174902287018062151138661569515488787264571898963262651967800349519335094063188306864655319091086919784974938926908474462485783 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanH0) - (((-q11EdgeS004G024082F03AtanDown) * q11EdgeS004G024082F03AtanP6) / (13 : Rat))) = N3.frac (-167485713616482186994314614906174902287018062151138661569515488787264571898963262651967800349519335094063188306864655319091086919784974938926908474462485783) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-42627980056355196829202545183502287924400347748539882695899537306898927694202137853457117906067718574151364844803304526100977236499 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (31907220026881072563671516297302911623113854934273789358351482653510907145342510893066237410002862168425392986389164201318525028386112386517 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-167485713616462085445697679830459789231750761316816099840906896299968810464891550780466234567656703364494886503698547321509661746338144268159025223658980073 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanH0) + (((-q11EdgeS004G024082F03AtanDown) * q11EdgeS004G024082F03AtanP6) / (13 : Rat))) = N3.frac (-167485713616462085445697679830459789231750761316816099840906896299968810464891550780466234567656703364494886503698547321509661746338144268159025223658980073) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-107670908553 : Int) * 549755813888 - (-53835454277 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G024082F03AtanUp - q11EdgeS004G024082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-167485713616462085445697679830459789231750761316816099840906896299968810464891550780466234567656703364494886503698547321509661746338144268159025223658980073 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-167485713614901592243360767209914422940734768150063107971496122757150420847012412930067438154766975155016737135790894577009886340972316697308599744126599913 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanH0) + (((-q11EdgeS004G024082F03AtanDown) * q11EdgeS004G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F03AtanUp - q11EdgeS004G024082F03AtanDown)) = N3.frac (-167485713614901592243360767209914422940734768150063107971496122757150420847012412930067438154766975155016737135790894577009886340972316697308599744126599913) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G024082F03AtanSeries.lo = N3.frac (-167485713616482186994314614906174902287018062151138661569515488787264571898963262651967800349519335094063188306864655319091086919784974938926908474462485783) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00e24319acaa2a7a
  have hBridge53 : q11EdgeS004G024082F03AtanSeries.hi = N3.frac (-167485713614901592243360767209914422940734768150063107971496122757150420847012412930067438154766975155016737135790894577009886340972316697308599744126599913) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45b667bd4b36429a
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-167485713616482186994314614906174902287018062151138661569515488787264571898963262651967800349519335094063188306864655319091086919784974938926908474462485783 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-167485713616482186994314614906174902287018062151138661569515488787264571898963262651967800349519335094063188306864655319091086919784974938926908474462485783 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanH0) - (((-q11EdgeS004G024082F03AtanDown) * q11EdgeS004G024082F03AtanP6) / (13 : Rat))) = q11EdgeS004G024082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-167485713614901592243360767209914422940734768150063107971496122757150420847012412930067438154766975155016737135790894577009886340972316697308599744126599913 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-167485713614901592243360767209914422940734768150063107971496122757150420847012412930067438154766975155016737135790894577009886340972316697308599744126599913 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G024082F03AtanDown * q11EdgeS004G024082F03AtanH0) + (((-q11EdgeS004G024082F03AtanDown) * q11EdgeS004G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F03AtanUp - q11EdgeS004G024082F03AtanDown)) = q11EdgeS004G024082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ee3a0c56e6efb160 : q11EdgeS004G024082F03AtanShifted.lo = N3.frac (24113071455753464363185082205052951215967781858351591703133906954328573398538075413326435589256969633683124286482545586160349622968743354847855481408805743645097448346777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a85df33b85bf0a38 : q11EdgeS004G024082F03AtanShifted.hi = N3.frac (24113071455904201625375463115767116216068444187458290916283084145092239239837320649618597642956397082758983439682776431431042267804908021525205655808951126072853315545959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanShifted_exact : atanS q11EdgeS004G024082F03AtanReduced = q11EdgeS004G024082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082F03AtanReduced q11EdgeS004G024082F03AtanRatio q11EdgeS004G024082F03AtanIndex q11EdgeS004G024082F03AtanSeries q11EdgeS004G024082F03AtanShifted
    q11EdgeS004G024082F03AtanIndex_exact q11EdgeS004G024082F03AtanRatio_exact q11EdgeS004G024082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082F03AtanSeries.lo = N3.frac (-167485713616482186994314614906174902287018062151138661569515488787264571898963262651967800349519335094063188306864655319091086919784974938926908474462485783) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00e24319acaa2a7a
  have hBridge9 : q11EdgeS004G024082F03AtanSeries.hi = N3.frac (-167485713614901592243360767209914422940734768150063107971496122757150420847012412930067438154766975155016737135790894577009886340972316697308599744126599913) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45b667bd4b36429a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-167485713616482186994314614906174902287018062151138661569515488787264571898963262651967800349519335094063188306864655319091086919784974938926908474462485783 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (24113071455753464363185082205052951215967781858351591703133906954328573398538075413326435589256969633683124286482545586160349622968743354847855481408805743645097448346777 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G024082F03AtanSeries.lo) = N3.frac (24113071455753464363185082205052951215967781858351591703133906954328573398538075413326435589256969633683124286482545586160349622968743354847855481408805743645097448346777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-167485713614901592243360767209914422940734768150063107971496122757150420847012412930067438154766975155016737135790894577009886340972316697308599744126599913 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (24113071455904201625375463115767116216068444187458290916283084145092239239837320649618597642956397082758983439682776431431042267804908021525205655808951126072853315545959 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G024082F03AtanSeries.hi) = N3.frac (24113071455904201625375463115767116216068444187458290916283084145092239239837320649618597642956397082758983439682776431431042267804908021525205655808951126072853315545959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082F03AtanShifted.lo = N3.frac (24113071455753464363185082205052951215967781858351591703133906954328573398538075413326435589256969633683124286482545586160349622968743354847855481408805743645097448346777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee3a0c56e6efb160
  have hBridge21 : q11EdgeS004G024082F03AtanShifted.hi = N3.frac (24113071455904201625375463115767116216068444187458290916283084145092239239837320649618597642956397082758983439682776431431042267804908021525205655808951126072853315545959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a85df33b85bf0a38
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (24113071455753464363185082205052951215967781858351591703133906954328573398538075413326435589256969633683124286482545586160349622968743354847855481408805743645097448346777 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (24113071455753464363185082205052951215967781858351591703133906954328573398538075413326435589256969633683124286482545586160349622968743354847855481408805743645097448346777 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G024082F03AtanSeries.lo) = q11EdgeS004G024082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (24113071455904201625375463115767116216068444187458290916283084145092239239837320649618597642956397082758983439682776431431042267804908021525205655808951126072853315545959 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (24113071455904201625375463115767116216068444187458290916283084145092239239837320649618597642956397082758983439682776431431042267804908021525205655808951126072853315545959 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G024082F03AtanSeries.hi) = q11EdgeS004G024082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e4468801567648cc : q11EdgeS004G024082F03AtanPositive.lo = N3.frac (232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2baffa5e9ecdcf28 : q11EdgeS004G024082F03AtanPositive.hi = N3.frac (232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F03AtanPositive_exact : atanP q11EdgeS004G024082F03AtanMagnitude = q11EdgeS004G024082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082F03AtanMagnitude q11EdgeS004G024082F03AtanReduced q11EdgeS004G024082F03AtanShifted q11EdgeS004G024082F03AtanPositive
    q11EdgeS004G024082F03AtanReduced_exact q11EdgeS004G024082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F03AtanMagnitude = N3.frac (1413328033473046930563) (209794193650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (209794193650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209794193649999999999 rfl
  have hInt7 : (1 : Int) * 209794193650000000000 < (1413328033473046930563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203533839823046930562 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082F03AtanShifted.lo = N3.frac (24113071455753464363185082205052951215967781858351591703133906954328573398538075413326435589256969633683124286482545586160349622968743354847855481408805743645097448346777) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee3a0c56e6efb160
  have hBridge24 : q11EdgeS004G024082F03AtanShifted.hi = N3.frac (24113071455904201625375463115767116216068444187458290916283084145092239239837320649618597642956397082758983439682776431431042267804908021525205655808951126072853315545959) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a85df33b85bf0a38
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (24113071455904201625375463115767116216068444187458290916283084145092239239837320649618597642956397082758983439682776431431042267804908021525205655808951126072853315545959 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F03AtanShifted.hi) = N3.frac (232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (24113071455753464363185082205052951215967781858351591703133906954328573398538075413326435589256969633683124286482545586160349622968743354847855481408805743645097448346777 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F03AtanShifted.lo) = N3.frac (232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082F03AtanPositive.lo = N3.frac (232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4468801567648cc
  have hBridge46 : q11EdgeS004G024082F03AtanPositive.hi = N3.frac (232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2baffa5e9ecdcf28
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F03AtanShifted.hi) = q11EdgeS004G024082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F03AtanShifted.lo) = q11EdgeS004G024082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082F03AtanValue_exact : atanI q11EdgeS004G024082F03AtanArgument = q11EdgeS004G024082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082F03AtanArgument q11EdgeS004G024082F03AtanMagnitude q11EdgeS004G024082F03AtanPositive q11EdgeS004G024082F03AtanValue
    q11EdgeS004G024082F03AtanMagnitude_exact q11EdgeS004G024082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F03AtanArgument = N3.frac (1413328033473046930563) (209794193650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (209794193650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209794193649999999999 rfl
  have hInt7 : (0 : Int) * 209794193650000000000 ≤ (1413328033473046930563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1413328033473046930563 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F03AtanPositive.lo = N3.frac (232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4468801567648cc
  have hBridge10 : q11EdgeS004G024082F03AtanPositive.hi = N3.frac (232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2baffa5e9ecdcf28
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1565080641902 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157888280954262426711639554354915989935546657174275849367149925327920129917173092943746440515934829144086113442418515823372176553363311423152146127345213814730082532458496 rfl
  have hInt13 : (232915659217707491933450982062071556290694615271125766233572454813898984505997880573399490377505776118220651081777773710727928961995030892349791813769073378360351138157721 : Int) * 1099511627776 < ((1565080641902 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5741291059100622088458246041922615146571863071651278476283645867803355144803741800479524182241166016227374979241133722315624539842263339462359737870786185269917467541503 rfl
  have hBridge14 : (rdn q11EdgeS004G024082F03AtanPositive.lo) = N3.frac (1565080641902) 1099511627776 := root129_rdn_cert (1565080641902 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1565080641904 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 159996082357905877643865728930632106896884179955405719386104196663108753022678687325385922060512293736944406247527436193226080588531957613081843071520794748904886457335807 rfl
  have hInt17 : (232915659217858229196459510832852536534795766602216658472132224605892285986514293665670269856515087741017640058468884531800189048939493806755580993635246634601179534682983 : Int) * 1099511627776 ≤ (1565080641904 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3633489655457171156232071466206498185234340290521408457329374532614732039298147418840042637663701423369082174132213352461720504673617149532662793695205251095113542664192 rfl
  have hBridge18 : (rup q11EdgeS004G024082F03AtanPositive.hi) = N3.frac (1565080641904) 1099511627776 := root129_rup_cert (1565080641904 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082F03AtanValue.lo = N3.frac (782540320951) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G024082F03AtanValue.hi = N3.frac (97817540119) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1565080641902 : Int) * 549755813888 = (782540320951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082F03AtanPositive.lo) = q11EdgeS004G024082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1565080641904 : Int) * 68719476736 = (97817540119 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082F03AtanPositive.hi) = q11EdgeS004G024082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082F03 : EV := ⟨⟨((1412420183313 : Rat) / 274877906944), ((5649680733261 : Rat) / 1099511627776)⟩, ⟨((3781059014289 : Rat) / 2199023255552), ((3781059014291 : Rat) / 2199023255552)⟩, ⟨((782540320951 : Rat) / 549755813888), ((97817540119 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G024082F03AtU_exact : edge q11EdgeS004G024082F03U q11EdgeS004G024082Y = q11EdgeS004G024082F03 := by
  refine q11Edge082_exact q11EdgeS004G024082F03U q11EdgeS004G024082Y q11EdgeS004G024082F03LogArgument q11EdgeS004G024082F03AtanArgument q11EdgeS004G024082F03LogValue q11EdgeS004G024082F03AtanValue q11EdgeS004G024082F03
    q11EdgeS004G024082F03LogArgument_exact q11EdgeS004G024082F03AtanArgument_exact q11EdgeS004G024082F03LogValue_exact q11EdgeS004G024082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F03U = N3.frac (32506544769880079402949) (5887976825446319005000) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (5887976825446319005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5887976825446319004999 rfl
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (32506544769880079402949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32506544769880079402949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082F03LogValue.lo = N3.frac (3781059014289) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082F03LogValue.hi = N3.frac (3781059014291) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3781059014289 : Int) * (2199023255552 : Int) = (3781059014289 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.lo) = N3.frac (3781059014289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3781059014291 : Int) * (2199023255552 : Int) = (3781059014291 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.hi) = N3.frac (3781059014291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082F03AtanValue.lo = N3.frac (782540320951) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G024082F03AtanValue.hi = N3.frac (97817540119) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3781059014289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1582035758737 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.lo) - (1 : Rat)) = N3.frac (1582035758737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32506544769880079402949 : Int) * (1582035758737 : Int) * (12947797967307694453789829365760000 : Int) = (51426516218935490482746227170315413 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.lo) - (1 : Rat))) = N3.frac (51426516218935490482746227170315413) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (782540320951 : Int) * (5057733580979568146011652096 : Int) = (5899946186793947908916328125 : Int) * 1177595365089263801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082F03AtanValue.lo) = N3.frac (5899946186793947908916328125) (5057733580979568146011652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((51426516218935490482746227170315413 : Int) * 5057733580979568146011652096 + (5899946186793947908916328125 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (66530378457127997129572027170315413 : Int) * 12947797967307694453789829365760000 * 5057733580979568146011652096 := rfl
  have hBridge57 : ((q11EdgeS004G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F03AtanValue.lo)) = N3.frac (66530378457127997129572027170315413) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3781059014291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1582035758739 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.hi) - (1 : Rat)) = N3.frac (1582035758739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32506544769880079402949 : Int) * (1582035758739 : Int) * (12947797967307694453789829365760000 : Int) = (51426516219000503572285987329121311 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.hi) - (1 : Rat))) = N3.frac (51426516219000503572285987329121311) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (632216697622446018251456512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (97817540119 : Int) * (632216697622446018251456512 : Int) = (737493273350185923468828125 : Int) * 1177595365089263801 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082F03AtanValue.hi) = N3.frac (737493273350185923468828125) (632216697622446018251456512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (632216697622446018251456512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((51426516219000503572285987329121311 : Int) * 632216697622446018251456512 + (737493273350185923468828125 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (66530378457212311284927587329121311 : Int) * 12947797967307694453789829365760000 * 632216697622446018251456512 := rfl
  have hBridge77 : ((q11EdgeS004G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F03AtanValue.hi)) = N3.frac (66530378457212311284927587329121311) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5649680733252 : Int) * 12947797967307694453789829365760000 ≤ (66530378457127997129572027170315413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12437227929498378822680032720191488 rfl
  have hInt80 : (66530378457127997129572027170315413 : Int) * 1099511627776 < ((5649680733252 : Int)+1) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510570037809315631109796645568511 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F03AtanValue.lo))) = N3.frac (5649680733252) 1099511627776 := root129_rdn_cert (5649680733252 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5649680733261 : Int)-1) * 12947797967307694453789829365760000 < (66530378457212311284927587329121311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1559238390587321453327368203534335 rfl
  have hInt84 : (66530378457212311284927587329121311 : Int) * 1099511627776 ≤ (5649680733261 : Int) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11388559576720373000462461162225664 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F03AtanValue.hi))) = N3.frac (5649680733261) 1099511627776 := root129_rup_cert (5649680733261 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082F03.g.lo = N3.frac (1412420183313) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5649680733252 : Int) * 274877906944 = (1412420183313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F03AtanValue.lo))) = q11EdgeS004G024082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082F03.g.hi = N3.frac (5649680733261) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5649680733261 : Int) * 1099511627776 = (5649680733261 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F03AtanValue.hi))) = q11EdgeS004G024082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082F03.l.lo = N3.frac (3781059014289) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3781059014289 : Int) * 2199023255552 = (3781059014289 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.lo) = q11EdgeS004G024082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082F03.l.hi = N3.frac (3781059014291) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3781059014291 : Int) * 2199023255552 = (3781059014291 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F03LogValue.hi) = q11EdgeS004G024082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082F03.a.lo = N3.frac (782540320951) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (782540320951 : Int) * 549755813888 = (782540320951 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G024082F03AtanValue.lo = q11EdgeS004G024082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082F03.a.hi = N3.frac (97817540119) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (97817540119 : Int) * 68719476736 = (97817540119 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G024082F03AtanValue.hi = q11EdgeS004G024082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082F03_exact : edge (q11EdgeS004G024082X + frequencyEdge 3) q11EdgeS004G024082Y = q11EdgeS004G024082F03 := by
  rw [q11EdgeS004G024082F03U_exact]
  exact q11EdgeS004G024082F03AtU_exact

end Li2Lean.P0.Q11Data
end
